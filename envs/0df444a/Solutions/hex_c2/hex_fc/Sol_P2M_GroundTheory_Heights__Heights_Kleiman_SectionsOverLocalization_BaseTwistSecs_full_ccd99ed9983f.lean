-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_BaseTwistSecs_full_ccd99ed9983f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:12:08.149851+00:00
-- url     : https://prove2.me/submissions/6c8e743b-2a10-4a31-8033-d3e8d4376d0b

import Mathlib
import Definitions.hex_6b.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisRest
import Definitions.hex_7e.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ZpowMemSubringOfInvMem
import Definitions.hex_dc.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEq
import Theorems.hex_e2.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_BaseTwistSecs_secOver_oneBlock_comp_19d5e1f8bd61
import Theorems.hex_57.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_BaseTwistSecs_twistSys_secs_eq_secOver_f362216ba854
import Theorems.hex_67.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_BaseTwistSecs_secOver_baseDeg_eq_c6c9f4879463
import Theorems.hex_4f.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_secOver_baseDeg_eq_6686f52d8faa
import Theorems.hex_66.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_secOver_oneBlock_comp_0af58fe1abe2
import Theorems.hex_f6.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_twistSys_secs_eq_secOver_12fb87ea09db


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
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.BaseTwistSecs
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.BaseTwistSecs
theorem _root_.solution : BaseTwistSecs.Statement := by
  intro S _ K _ _ ι _ Ω _ _ y k₀ N e x hx hy c
  rw [twistSys_secs_eq_secOver, secOver_baseDeg_eq y k₀ hy, hx, secOver_oneBlock_comp]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.BaseTwistSecs
