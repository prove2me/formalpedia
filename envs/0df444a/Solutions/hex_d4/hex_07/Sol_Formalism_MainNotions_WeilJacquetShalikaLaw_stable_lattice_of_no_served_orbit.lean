-- Prove2me | solution 1 for Formalism.MainNotions.WeilJacquetShalikaLaw.stable_lattice_of_no_served_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:10:32.779615+00:00
-- url     : https://prove2.me/submissions/73a1ac8d-9474-4dea-9b25-871e188f8a63

import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_44.hex_28.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_DvdCondNIffCls
import Definitions.hex_63.hex_56.Def_Development_AutomorphicArithmetic_OrbitLabellings_NotIsCsOfGIdx
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Theorems.hex_a7.hex_30.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_used_muAt
import Theorems.hex_b3.hex_4e.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_lowS_eq_lowFE
import Theorems.hex_c8.hex_7b.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_period_ge
import Theorems.hex_14.hex_db.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_nuIn_mem_Sram
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.WeilJacquetShalikaLaw
theorem _root_.solution {K : Consts} {Dx : DivX D} {T : TwForms D} {lev : LevelData D} {Xe : ErrX D} {ce : ErrC}
    (hP : PairInt D Dx T) (hE : ErrDefs D L Xe lev K ce) (hF : L.FDef)
    (h : ColumnValuationAwayFromTypePrimes D L K Dx T lev Xe ce 1) :
    ∀ u (w : D.what₂.places.Pl), D.what₂.places.resChar w ≠ (D.mem u).A.T →
      D.what₂.places.resChar w ∉ ({D.host.g 0, D.host.g 1} : Finset ℕ) →
      ∀ (φ : (D.div.Nu u).V), φ ∈ MramL D u →
      ∀ F ∈ (D.what₂.Mtilde (D.what₂.muAt w)).carrier, F ∈ D.what₂.V0 (D.what₂.muAt w) →
        ∃ y : D.what₂.LL, D.what₂.embLL y = D.what₂.perCol u (D.what₂.muAt w) (D.jN u φ) F ∧
          (y = 0 ∨ ur D w (∑ j ∈ SizeData₂.lifts D, (L.F j w - L.E u j w)) ≤ (vAdd (D.plEq w) y : ℝ)) := by
  intro u w hT' hg' φ hφ Fv hFv hV0
  have hc := h hF hE u w hT' hg' (D.what₂.muAt w) (used_muAt D w) (Dx.Qp_muAt w) (D.nuIn u φ)
    (nuIn_mem_Sram D u w φ hφ)
  obtain ⟨y, hy1, hy2⟩ := period_ge hP hE.dgam u w hT' φ _ (D.what₂.muAt w) (used_muAt D w) (Dx.Qp_muAt w) hc
    Fv hFv hV0
  refine ⟨y, hy1, ?_⟩
  rw [lowS_eq_lowFE hE.edef, one_mul, add_sub_cancel_right] at hy2
  exact hy2
end Formalism.MainNotions.WeilJacquetShalikaLaw
