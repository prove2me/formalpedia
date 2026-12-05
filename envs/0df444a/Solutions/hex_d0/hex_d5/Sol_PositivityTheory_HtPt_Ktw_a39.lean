-- Prove2me | solution 1 for PositivityTheory.HtPt.Ktw.a39
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:26:26.281328+00:00
-- url     : https://prove2.me/submissions/69cd82a2-3ab9-49d4-94d1-129f561258b8

import Mathlib
import Definitions.hex_d0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PInterNumTieX
import Definitions.hex_c1.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PRestrictQuotX
import Definitions.hex_3d.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSnapperDevissage
import Definitions.hex_6c.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSnapperQuotDevissageX
import Definitions.hex_28.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSnapperHyperplane
import Definitions.hex_ed.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSnapperHyperplaneMid
import Definitions.hex_58.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSnapper
import Definitions.hex_82.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSnapperSectionX
import Definitions.hex_5a.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSnapperDiffPoly
import Definitions.hex_8b.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleZFinite
import Definitions.hex_42.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleZExtend
import Definitions.hex_21.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleZChartSpan
import Definitions.hex_6d.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleZChartRing
import Definitions.hex_16.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleCech
import Definitions.hex_0e.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleZFamily
import Definitions.hex_e5.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PVeryAmpleZTwistX
import Definitions.hex_ef.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSubFamilyTwistPow
import Definitions.hex_07.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCechHdegOfSub
import Definitions.hex_3c.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCechDouble
import Definitions.hex_9d.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleZColumns
import Definitions.hex_59.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PVeryAmpleZRowsX
import Definitions.hex_25.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleVanish
import Definitions.hex_72.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PExtension
import Definitions.hex_69.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleSnapper
import Definitions.hex_48.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_LineBundleTwistVanish
import Definitions.hex_c1.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleHilbert
import Definitions.hex_f9.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleDegree
import Definitions.hex_04.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleDim
import Definitions.hex_f8.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleSecs
import Definitions.hex_16.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountTop
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_9f.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTildeTail
import Definitions.hex_19.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PFiniteSections
import Definitions.hex_7b.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFiltFinite
import Definitions.hex_91.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsMemSupport
import Definitions.hex_67.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFilt
import Definitions.hex_c6.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFiltKernel
import Definitions.hex_02.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFiltStep
import Definitions.hex_57.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleTwistLocal
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_23.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGeneratedAmple
import Definitions.hex_3f.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleCover
import Definitions.hex_05.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTildeFinite
import Definitions.hex_b3.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PQuotSectionsFinite
import Definitions.hex_35.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PIdealTwistFamily
import Definitions.hex_b3.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_FiniteHZeroOfExact
import Definitions.hex_97.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropTerm
import Definitions.hex_8f.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleEmbedNumbers
import Definitions.hex_80.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PInterNumPoint
import Definitions.hex_9c.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PHilbertPoint
import Definitions.hex_6f.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropHilbW
import Definitions.hex_ae.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationPoint
import Definitions.hex_7a.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PRestriction
import Definitions.hex_34.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PLineTwist
import Definitions.hex_82.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PRestrictTwist
import Definitions.hex_9b.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleEmbedSections
import Definitions.hex_0a.hex_c4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Imports
import Definitions.hex_7d.hex_65.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_A36
import Theorems.hex_c6.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Extension_proof_3fa22c8847fa
import Theorems.hex_65.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_FinGradedSub_tildeSys_natCast_eq_twist_41df907cb2a2
import Theorems.hex_62.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_HilbertPositive_full_f8ebecc6ab06
import Theorems.hex_63.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Top_proof_2c6a4ff4ed89
import Theorems.hex_d0.hex_65.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_twistVanishAll_closed_359bf4bb09ee
import Theorems.hex_06.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SnapperFinite_closed_70a96a04f6b0
import Theorems.hex_c7.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TwistFinite_full_693a6af3d8b3
import Theorems.hex_72.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleDegree_proof_8023612bf403
import Theorems.hex_89.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleDim_proof_ca6c5fc10660
import Theorems.hex_e8.hex_25.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleHilbert_proof_30eadb7adf9a
import Theorems.hex_42.hex_77.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleSecs_proof_ecd492e14d28
import Theorems.hex_95.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleSnapper_proof_c990f3b5fcc4
import Theorems.hex_3c.hex_45.Thm_PositivityTheory_HtPt_Ktw_a2
import Theorems.hex_6d.hex_6e.Thm_PositivityTheory_HtPt_Ktw_a29
import Theorems.hex_73.hex_cb.Thm_PositivityTheory_HtPt_Ktw_a32
import Theorems.hex_3f.hex_67.Thm_PositivityTheory_HtPt_Ktw_a34
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Filter
noncomputable section
universe u v w
section Lemmas
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}
end Lemmas
end
end GroundTheory.Heights₂.Heights.Kleiman
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u v w
theorem AmpleVanish.proof (hC : VeryAmpleCech.Statement.{u, v, w}) (hE : Extension.Statement.{u, v, w})
    (hT : TildeVanish.Statement.{u, v, w}) : AmpleVanish.Statement.{u, v, w} := by
  intro S _ _ Ω _ _ N x E _ _ _ _ F hF H hH
  obtain ⟨r, h, hh⟩ := hH
  obtain ⟨F', hF', hiso⟩ := hC S Ω N x E F hF H r h hh
  obtain ⟨M, -, hM⟩ := hE S Ω r h E F' hF'
  obtain ⟨c₀, hc₀⟩ := hT S Ω r h E M
  refine ⟨c₀.toNat, fun i a hi ha => ?_⟩
  obtain ⟨e⟩ := hiso a i
  have hsys : F'.toSubSystem = M.tildeSys 0 := SubSystem.ext_sub fun J => (hM J).symm
  have hv := hc₀ i hi a (by omega)
  rw [M.tildeSys_natCast_eq_twist a, ← hsys] at hv
  exact e.toEquiv.subsingleton
end
end GroundTheory.Heights₂.Heights.Kleiman
end
section
namespace PositivityTheory.HtPt.Ktw
theorem a35 :
    GroundTheory.Heights₂.Heights.Kleiman.AmpleVanish.Statement.{0, 0, 0} :=
  GroundTheory.Heights₂.Heights.Kleiman.AmpleVanish.proof a34
    GroundTheory.Heights₂.Heights.Kleiman.Extension.proof a2
end PositivityTheory.HtPt.Ktw
end
section
namespace PositivityTheory.HtPt.Ktw
theorem a36 :
    GroundTheory.Heights₂.Heights.Kleiman.VeryAmpleSnapper.Statement.{0, 0} :=
  GroundTheory.Heights₂.Heights.Kleiman.VeryAmpleSnapper.proof
    GroundTheory.Heights₂.Heights.Kleiman.SnapperFinite.closed a32
    GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.twistVanishAll_closed a35
end PositivityTheory.HtPt.Ktw
end
section
namespace PositivityTheory.HtPt.Ktw
theorem a37 :
    GroundTheory.Heights₂.Heights.Kleiman.VeryAmpleHilbert.Statement.{0, 0} :=
  GroundTheory.Heights₂.Heights.Kleiman.VeryAmpleHilbert.proof a36
end PositivityTheory.HtPt.Ktw
end
section
namespace PositivityTheory.HtPt.Ktw
theorem a38 :
    GroundTheory.Heights₂.Heights.Kleiman.VeryAmpleDegree.Statement.{0, 0} :=
  GroundTheory.Heights₂.Heights.Kleiman.VeryAmpleDegree.proof
    GroundTheory.Heights₂.Heights.Kleiman.VeryAmpleDim.proof
    GroundTheory.Heights₂.Heights.Kleiman.VeryAmpleSecs.proof a37
end PositivityTheory.HtPt.Ktw
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ktw
theorem solution :
    GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Top.Statement.{0, 0} := by
  exact GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Top.proof
    GroundTheory.Heights₂.Heights.Kleiman.HilbertPositive.full a29
    GroundTheory.Heights₂.Heights.Kleiman.TwistFinite.full
    GroundTheory.Heights₂.Heights.Kleiman.VeryAmpleDim.proof a38
