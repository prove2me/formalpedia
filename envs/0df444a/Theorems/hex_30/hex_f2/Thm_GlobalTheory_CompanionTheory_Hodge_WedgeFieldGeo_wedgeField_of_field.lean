-- Prove2me | Theorems.hex_30.hex_f2.Thm_GlobalTheory_CompanionTheory_Hodge_WedgeFieldGeo_wedgeField_of_field
-- name    : GlobalTheory.CompanionTheory.Hodge.WedgeFieldGeo.wedgeField_of_field
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T11:25:18.444761+00:00
-- url     : https://prove2.me/theorems/30f2fafb-c037-5887-80fc-e776022ee616
-- title:
--   Wedge Field Geo: wedge Field of field
-- statement:
--   The Wedge Field Geo construction uses the wedge Field of field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WedgeFieldOfField.lean#L17-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WedgeFieldOfField.lean#L17-L37

import Mathlib
import Definitions.hex_c7.hex_02.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_H1DimGeAbelianDim
import Definitions.hex_5c.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WedgeOfBijective
import Definitions.hex_8a.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WedgeFieldOfField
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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory.CompanionTheory.Hodge.WedgeField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.WedgeFieldGeo

theorem GlobalTheory.CompanionTheory.Hodge.WedgeFieldGeo.wedgeField_of_field :
    DescentSt → LowSt → SteinSt → H1StructureFieldDim → VanSt → HopfSt → HopfFieldSt → WedgeFieldSt := by sorry
