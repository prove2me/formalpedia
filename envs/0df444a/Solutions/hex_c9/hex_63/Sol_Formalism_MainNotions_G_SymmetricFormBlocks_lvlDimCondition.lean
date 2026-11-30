-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.lvlDimCondition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:17:42.730363+00:00
-- url     : https://prove2.me/submissions/8e77a69b-e94f-43e6-9790-6db889615985

import Definitions.hex_b0.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_LvlDimGen
import Definitions.hex_68.hex_6f.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_TheoremM
import Definitions.hex_c5.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_LvlDimCondition
import Theorems.hex_ae.hex_89.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_preF_ne_zero
import Theorems.hex_cc.hex_4d.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_den_Y
import Theorems.hex_89.hex_de.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_xiMons_free
import Theorems.hex_40.hex_06.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_xiMons_mem
import Theorems.hex_59.hex_ac.Thm_Formalism_GM_M_gens_mem_SSZ
import Theorems.hex_56.hex_bd.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_lvlDim_gen
import Theorems.hex_c7.hex_21.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_span_SSZ_fin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}
set_option maxHeartbeats 800000
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution : RestLvlDim C0 CE1 CE2 X := by
  classical
  intro aTop _ aPlus _ b _ x hx
  have hL : (gB C0 CE1 CE2 X aTop aPlus b).LevelOK x.1 x.2 := by
    unfold lv levels at hx
    exact (Finset.mem_filter.1 hx).2
  have hfd : FiniteDimensional ℚ_[X.p]
      (Submodule.span ℚ_[X.p] ((gB C0 CE1 CE2 X aTop aPlus b).gens X.p (r := X.r) x.1 x.2)) := by
    have h1 := span_SSZ_fin C0 CE1 CE2 X aTop aPlus b
    have hle : Submodule.span ℚ_[X.p] ((gB C0 CE1 CE2 X aTop aPlus b).gens X.p (r := X.r) x.1 x.2) ≤
        Submodule.span ℚ_[X.p]
          (((gB C0 CE1 CE2 X aTop aPlus b).SSZ X.p (r := X.r) :
            Submodule ℤ_[X.p] (MvPolynomial (Formalism.GM.M.BVar (2 * X.s + 1) X.r (gB C0 CE1 CE2 X aTop aPlus b).T.t) ℚ_[X.p])) :
              Set (MvPolynomial (Formalism.GM.M.BVar (2 * X.s + 1) X.r (gB C0 CE1 CE2 X aTop aPlus b).T.t) ℚ_[X.p])) :=
      Submodule.span_le.2 fun y hy => Submodule.subset_span
        (Formalism.GM.M.gens_mem_SSZ (p := X.p) (r := X.r) (gB C0 CE1 CE2 X aTop aPlus b) x.1 x.2 hL y hy)
    exact Submodule.finiteDimensional_of_le hle
  exact lvlDim_gen (gB C0 CE1 CE2 X aTop aPlus b) x.1 x.2 (preF_ne_zero _ _ _) (den_Y _ _ _) hfd
    (xiMons_free _ _) (xiMons_mem _ _)
end Formalism.MainNotions.G.SymmetricFormBlocks
