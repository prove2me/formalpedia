-- Prove2me | Theorems.hex_1f.hex_18.Thm_PositivityTheory_Xgn_ImageLatticeBaseChange_isBaseChange_bcMap
-- name    : PositivityTheory.Xgn.ImageLatticeBaseChange.isBaseChange_bcMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:59:20.772184+00:00
-- url     : https://prove2.me/theorems/1f18db76-b879-5c95-805d-88d23a16d7cd
-- title:
--   Image Lattice Base Change: is Base Change bc Map
-- statement:
--   The Image Lattice Base Change construction uses the is Base Change bc Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ImageLatticeBaseChange.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ImageLatticeBaseChange.lean#L20-L22

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_6f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeGoodBaseChangeStatement
import Definitions.hex_13.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XGraphRestrictBc
import Definitions.hex_17.hex_bf.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ImageLatticeBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.ImageLatticeBaseChange
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]

theorem PositivityTheory.Xgn.ImageLatticeBaseChange.isBaseChange_bcMap (C : Type) [Field C] [Algebra Ω C] (m : ℕ) :
    IsBaseChange C (bcMap Ω C (Fin m)) := by sorry
