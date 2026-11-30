-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_InterNumEventual_tensorSub_eq_twistPows_567d24267597
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:42:03.478775+00:00
-- url     : https://prove2.me/submissions/733243f6-1450-4dcf-83bd-5bbf028f7238

import Mathlib
import Definitions.hex_bd.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StInterNumEventual
import Definitions.hex_92.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PRestrLenEuler
import Definitions.hex_58.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSnapper
import Definitions.hex_2a.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSnapperSection
import Definitions.hex_5a.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSnapperDiffPoly
import Definitions.hex_62.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PInterNumEventual
import Theorems.hex_d5.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_InterNumEventual_tensorSub_sub_04719375293b
import Theorems.hex_ea.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SnapperSections_twistPows_sub_b24747823eaf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Filter
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.InterNumEventual
variable {k : Type u} [Field k] {Ω : Type w} [Field Ω] [Algebra k Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.InterNumEventual
theorem _root_.solution {n : ℕ} (L : Fin n → SubSystem k x Ω) (T : Finset (Fin n)) :
    tensorSub L T = (twistSys k x 0).twistPows n L (ind T) :=
  SubSystem.ext_sub fun I => by rw [tensorSub_sub, SnapperSections.twistPows_sub]
end GroundTheory.Heights₂.Heights.Kleiman.InterNumEventual
