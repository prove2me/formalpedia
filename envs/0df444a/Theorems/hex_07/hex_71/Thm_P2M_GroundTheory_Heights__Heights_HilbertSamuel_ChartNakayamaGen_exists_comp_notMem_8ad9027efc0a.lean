-- Prove2me | Theorems.hex_07.hex_71.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_exists_comp_notMem_8ad9027efc0a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_exists_comp_notMem_8ad9027efc0a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:18:15.082401+00:00
-- url     : https://prove2.me/theorems/0771a50b-099a-542a-86e1-49d9d0817406
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen exists comp not Mem 8ad9027efc0a: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen exists comp not Mem 8ad902
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen exists comp not Mem 8ad9027efc0a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Nakayama Gen exists comp not Mem 8ad9027efc0a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartNakayamaGenLocal.lean#L53-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartNakayamaGenLocal.lean#L53-L61

import Mathlib
import Definitions.hex_d6.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNear
import Definitions.hex_27.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartNakayamaGenAgree
import Definitions.hex_1e.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartNakayamaGenLocal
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartNakayamaGen
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_exists_comp_notMem_8ad9027efc0a {P : Ideal (MRingOver S ι)} {b : MRingOver S ι} (hb : b ∉ P) :
    ∃ δ : K → ℕ, comp (fun k => (δ k : ℤ)) b ∉ P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartNakayamaGen».«exists_comp_notMem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_exists_comp_notMem_8ad9027efc0a
