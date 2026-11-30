-- Prove2me | solution 1 for Formalism.MainNotions.CartierLocalBounds.family_statement_of_all_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:58:16.867159+00:00
-- url     : https://prove2.me/submissions/119d7091-8302-439a-a839-033e17f9e0d9

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_76.hex_69.Def_Formalism_SharpRestriction_Divisibility_CartierLocalBounds
import Theorems.hex_9a.hex_42.Thm_Formalism_MainNotions_CartierLocalBounds_local_admissible_of_admissible
import Theorems.hex_7b.hex_ec.Thm_Formalism_MainNotions_FamCore_exists_pt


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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.CartierLocalBounds
open Formalism.BasicNotions
attribute [instance] LocD.instTt LocD.modTt
variable (D : Formalism.BasicNotions.D7) (X : DivX D) (Y : ModuliIntegralCharts.Prov D) (Lc : Loc D X Y)
namespace Formalism.MainNotions.CartierLocalBounds
theorem _root_.solution (h : RealisationStatementAll) {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
    (YF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), ModuliIntegralCharts.Prov (Fm.D x i))
    (LF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Loc (Fm.D x i) (Fm.X x i) (YF x hx i)) (CH : ℝ) :
    KudlaFamilyStatement Fm YF LF CH := by
  intro hA
  obtain ⟨x0, -, hx1, -, ⟨i0⟩⟩ := Fm.toFamCore.exists_pt 0
  have hA0 := hA _ hx1 i0
  obtain ⟨hP, C, hC⟩ := h hA0.2.2.2.1 hA0.2.2.2.2.2.2
  exact ⟨fun x hx i s y => (hC _ _ _ (local_admissible_of_admissible (hA x hx i) s y)).1, hP,
    fun x hx i s y => (hC _ _ _ (local_admissible_of_admissible (hA x hx i) s y)).2.1,
    fun x hx i s y => (hC _ _ _ (local_admissible_of_admissible (hA x hx i) s y)).2.2.1, C,
    fun x hx i s y => (hC _ _ _ (local_admissible_of_admissible (hA x hx i) s y)).2.2.2⟩
end Formalism.MainNotions.CartierLocalBounds
