-- Prove2me | Theorems.hex_3a.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_EulerVar_coh_top_0e23255d7846
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_EulerVar_coh_top_0e23255d7846
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:39:12.986127+00:00
-- url     : https://prove2.me/theorems/3ae2b98f-96cb-4a2a-96ec-1cdeb4d6e3cc
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Euler Var coh top 0e23255d7846: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Euler Var coh top 0e23255d
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Euler Var coh top 0e23255d7846 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Euler Var coh top 0e23255d7846 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CechHcEqCoh.lean#L44-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CechHcEqCoh.lean#L44-L57

import Mathlib
import Definitions.hex_0d.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechHcSubsingletonOfBlock
import Definitions.hex_db.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_DegZero
import Definitions.hex_22.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechSES
import Definitions.hex_af.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechDDeg
import Definitions.hex_a2.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SnapperComponentMulX
import Definitions.hex_a1.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CechHcSubsingletonOfBij
import Definitions.hex_4a.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PQuotPartGraded
import Definitions.hex_49.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechHcEqCoh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (cechHc quotPart CechC)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.EulerVar
variable {F : Type} [Field F] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)]
  [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_EulerVar_coh_top_0e23255d7846 {M : Type} [AddCommGroup M] [Module (MRingOver F ι) M] [Module F M]
    [IsScalarTower F (MRingOver F ι) M] (𝓜 : (K → ℤ) → Submodule F M) (c : K → ℤ) :
    Subsingleton (EulerSES.coh (fun n => KH.cechCc ι 𝓜 c n) (fun n => (KH.cechD F ι M n).restrictScalars F)
      (∑ k, (Fintype.card (ι k) - 1) + 1)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«EulerVar».«coh_top» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_EulerVar_coh_top_0e23255d7846
