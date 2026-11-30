-- Prove2me | Theorems.hex_0d.hex_a8.Thm_PositivityTheory_Xgn_ImageLatticeBaseChange_locFree_div
-- name    : PositivityTheory.Xgn.ImageLatticeBaseChange.locFree_div
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:59:21.104484+00:00
-- url     : https://prove2.me/theorems/0da85858-2a4f-5600-a24f-a02e8d363657
-- title:
--   Image Lattice Base Change: loc Free div
-- statement:
--   The Image Lattice Base Change construction uses the loc Free div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ImageLatticeBaseChange.lean#L24-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ImageLatticeBaseChange.lean#L24-L66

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

theorem PositivityTheory.Xgn.ImageLatticeBaseChange.locFree_div (R : Subalgebra o Ω) {m : ℕ} {w : Ω} (hw : w ≠ 0)
    (L : AddSubgroup (Fin m → Ω)) (hL : ∀ v, v ∈ L ↔ ∀ i, w * v i ∈ R) : LocFree R m L := by sorry
