-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.down_move_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:48:47.145405+00:00
-- url     : https://prove2.me/submissions/27a03210-7aa6-45d0-b22c-d34603f185b7

import Definitions.hex_3f.hex_fc.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CongruenceNoKernelOfLevelZeroIdentities
import Definitions.hex_69.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_DiamondCommDistinctPlaces
import Definitions.hex_b6.hex_71.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_PSplitT
import Definitions.hex_c6.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_AdmissibleStabilisersOfCompatibleForms
import Definitions.hex_42.hex_8f.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_ComplexSpanBlockActionStable
import Definitions.hex_c7.hex_a8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_LocalUnitaryOfMatchingZero
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_4d.hex_ba.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_PClassE
import Definitions.hex_7b.hex_32.Def_Formalism_LocalToGlobal_GlobalTheory_EqGlobOfHat
import Definitions.hex_77.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_NaturalTranslateAdelicFunction
import Theorems.hex_de.hex_04.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_down_move_natural
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
theorem _root_.solution (T : Forms0 D u) (v : (D.mem u).A.vT) (c : (D.mem u).C.cls 0) (x : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c))
    (hx : x ((D.fm u).te 0 v c) = 1) : ∃ η, IsDnMvF T v c x η := by
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0, LinearMap.zero_apply] at hx; exact zero_ne_one hx
  obtain ⟨γ, η, κ, hs, hrel, htr⟩ := down_move_natural T v c x hx0
  exact ⟨η, γ, κ, hs, hrel, htr⟩
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
