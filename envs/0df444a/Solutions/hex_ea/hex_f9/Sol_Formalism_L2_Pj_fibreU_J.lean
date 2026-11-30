-- Prove2me | solution 1 for Formalism.L2.Pj.fibreU_J
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:38:21.232111+00:00
-- url     : https://prove2.me/submissions/9d02f42e-b7f3-4059-84cf-fd0c2589e014

import Definitions.hex_c4.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonal
import Definitions.hex_28.hex_5b.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifGen
import Definitions.hex_4e.hex_98.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifDom
import Definitions.hex_df.hex_37.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifLeaves
import Theorems.hex_76.hex_8f.Thm_Formalism_L2_Pj_fibreU_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open MeasureTheory
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.Pj
theorem _root_.solution {hN : N1c} {Q : Par D} {hpq : ∀ j, 1 ≤ (Q.Dw j).p + (Q.Dw j).q} {j : ℕ} {hj : InR D j}
    {σ : Q.c.F →+* ℂ} {hσ : GoodEmb Q.c σ} {hR : RelabType Q.c σ (Q.Dw j)} {hM : ModelEx hN Q hpq j hj σ hσ hR}
    (hF : FrameEx hM) (hT : TanLin (Q.Xo j)) (hB : FibTri (letE (Q.Dw j)) (famJ hN Q hpq j σ hσ hR) (modelsJ hM)) :
    FibreU (unfJ hF) :=
  fibreU_of _ _ _ hF.choose hF.choose_spec hT hB
end Formalism.L2.Pj
