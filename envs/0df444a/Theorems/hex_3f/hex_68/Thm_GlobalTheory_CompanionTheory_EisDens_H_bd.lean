-- Prove2me | Theorems.hex_3f.hex_68.Thm_GlobalTheory_CompanionTheory_EisDens_H_bd
-- name    : GlobalTheory.CompanionTheory.EisDens.H_bd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:08:04.380728+00:00
-- url     : https://prove2.me/theorems/3f683d14-4bc2-5826-a7f7-502ae92cbb1c
-- title:
--   Eis Dens: H bd
-- statement:
--   The Eis Dens construction uses the H bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralLeOfMinor.lean#L207-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralLeOfMinor.lean#L207-L210

import Mathlib
import Definitions.hex_99.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_EmDefs
import Definitions.hex_2a.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralLeOfMinor
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisDens
variable {X N : Type} [MeasurableSpace X] [MeasurableSpace N] {lam : Measure N} [SFinite lam]
  {k : N → X → ℂ}

theorem GlobalTheory.CompanionTheory.EisDens.H_bd (g : N → ℂ) (hg : Integrable g lam) (hk1 : ∀ x z, ‖k x z‖ ≤ 1) (z : X) :
    ‖∫ x, g x * k x z ∂lam‖ ≤ ∫ x, ‖g x‖ ∂lam := by sorry
