-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.siegelMassRatio_of_LI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:38:13.26092+00:00
-- url     : https://prove2.me/submissions/2547f4a0-f4cd-40b4-828e-c31f2e3a166f

import Definitions.hex_fd.hex_d6.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_MassConstSucc
import Definitions.hex_be.hex_7a.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsMassConstOne
import Definitions.hex_43.hex_33.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsFixF
import Definitions.hex_7e.hex_f0.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_LiStatOf
import Definitions.hex_24.hex_62.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_MassLand
import Definitions.hex_b8.hex_6c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SiegelMassRatioOfLI
import Theorems.hex_06.hex_e1.Thm_Formalism_HermitianLattices_Ext_L3_massConst_all
import Theorems.hex_d3.hex_1e.Thm_Formalism_HermitianLattices_Ext_L3_exists_fixF
import Theorems.hex_22.hex_08.Thm_Formalism_HermitianLattices_Ext_L3_finiteDimensional_of_ortho
import Theorems.hex_d6.hex_fb.Thm_Formalism_HermitianLattices_Ext_L3_finrank_of_ortho
import Theorems.hex_c3.hex_98.Thm_Formalism_HermitianLattices_Ext_L3_isIntegralLat_of_ortho
import Theorems.hex_f1.hex_8f.Thm_Formalism_HermitianLattices_Ext_L3_isLattice_of_ortho
import Theorems.hex_80.hex_f6.Thm_Formalism_HermitianLattices_Ext_L3_isTotPosDef_of_ortho
import Theorems.hex_06.hex_14.Thm_Formalism_HermitianLattices_Ext_L3_lamG_eq_one_of_ortho
import Theorems.hex_91.hex_12.Thm_Formalism_HermitianLattices_Ext_L3_massRatio_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3
namespace Formalism.HermitianLattices.Ext.L3
theorem _root_.solution (hH : HermRepUnram) (hLI : LIStat) : Formalism.HermitianLatticesTheory.SiegelMassRatio := by
  intro K _ _ _ hK M hM V V' _ _ _ _ _ _ _ _ h h' L L' hs hs' hL hL'
  obtain ⟨F, _, _, _, hF⟩ := exists_fixF K hK
  obtain ⟨c₁, hc₁, hall⟩ := massConst_all hH hLI hK hF
  have := finiteDimensional_of_ortho hL
  have := finiteDimensional_of_ortho hL'
  have e1 := hall M (by omega) V h L hs (isTotPosDef_of_ortho hK hs hL) (finrank_of_ortho hL)
    (isLattice_of_ortho hL) (isIntegralLat_of_ortho hL)
  have e2 := hall (M - 1) (by omega) V' h' L' hs' (isTotPosDef_of_ortho hK hs' hL')
    (finrank_of_ortho hL') (isLattice_of_ortho hL') (isIntegralLat_of_ortho hL')
  rw [lamG_eq_one_of_ortho hK hF hs hL, mul_one] at e1
  rw [lamG_eq_one_of_ortho hK hF hs' hL', mul_one] at e2
  have hprod : ∏ j ∈ Finset.Icc 2 M, Formalism.HermitianLatticesTheory.massRatioRightSide K j =
      (∏ j ∈ Finset.Icc 2 (M - 1), Formalism.HermitianLatticesTheory.massRatioRightSide K j) * Formalism.HermitianLatticesTheory.massRatioRightSide K M := by
    have := Finset.prod_Icc_succ_top (a := 2) (b := M - 1) (by omega)
      (fun j => Formalism.HermitianLatticesTheory.massRatioRightSide K j)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ M)] at this
  have hP : 0 < ∏ j ∈ Finset.Icc 2 (M - 1), Formalism.HermitianLatticesTheory.massRatioRightSide K j :=
    Finset.prod_pos fun j hj => massRatio_pos hK j (Finset.mem_Icc.mp hj).1
  rw [e1, e2, hprod, div_eq_iff (by positivity)]
  ring
end Formalism.HermitianLattices.Ext.L3
