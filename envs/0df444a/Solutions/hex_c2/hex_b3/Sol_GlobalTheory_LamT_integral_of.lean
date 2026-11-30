-- Prove2me | solution 1 for GlobalTheory.LamT.integral_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:13:39.817132+00:00
-- url     : https://prove2.me/submissions/451f2900-e805-488d-a13a-37550fd78473

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_UnivFrame
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_44.hex_72.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementS
import Definitions.hex_6f.hex_59.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IntegralOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LamT
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.LamCM Formalism.L2.Pj MeasureTheory
open GlobalTheory.CM GlobalTheory.Frames
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
attribute [instance] CMPt.fK CMPt.nfK CMPt.algK
variable {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.LamT
theorem _root_.solution (T : CDVR) (io : c.F →+* T.Fr) (y : letI := io.toAlgebra; FrPt Xo c T.Fr)
    {G : SAB H (Sp T.V)} {t' : SAB H (Sp T.Fr)} :
    letI := io.toAlgebra
    ∀ (m1 : SABMap t' Xo.univ.t y.x) (m2 : SABMap t' G (spMap (algebraMap T.V T.Fr))),
      LieInt T io m1 m2 y.u → SecInt T m1 m2 y.s → Integral T io y := by
  intro m1 m2 hL hS
  obtain ⟨θ, hθ, w2, σ, θ2, hr2, hm2, hp, w1, s1, hr1, hm1, hg1⟩ := hS
  unfold Integral
  exact ⟨G, t', m1, m2, hL, θ, hθ, w1, w2, σ, s1, θ2, hr1, hr2, hm1, hm2, hp, hg1⟩
end GlobalTheory.LamT
