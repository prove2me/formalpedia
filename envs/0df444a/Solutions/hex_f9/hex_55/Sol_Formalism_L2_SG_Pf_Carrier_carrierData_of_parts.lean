-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.carrierData_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:18:03.165947+00:00
-- url     : https://prove2.me/submissions/71196c86-7241-4ea4-bae3-bcac2a2c681a

import Mathlib
import Definitions.hex_99.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierCut
import Definitions.hex_da.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierParts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier
open Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] instCM
attribute [instance] Parts.pN Parts.pI Parts.qN Parts.qI Parts.pF Parts.qF
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
namespace Formalism.L2.SG.Pf.Carrier
theorem _root_.solution (P : Parts X u u') (sc : ℝ) (i0 i0' : ∀ _ : InfinitePlace X.B.I.F, Fin D.R.k)
    (FdN FdN' : Set X.B.I.Ginf) (νq : X.B.I.Ginf → Measure X.B.I.Ginf) (C₄ jn CA : ℝ)
    (G0 : Formalism.FourierDecayAlt.Sz.Glob (InfinitePlace D.host.E)) (de de' : ℕ → ℝ) (l : ℕ) (C₆ : ℝ)
    (h1 : P.Pins CA G0 de de' l) (h2 : P.Built) (h3 : P.FromX) (h4 : P.Base i0 i0')
    (h5 : P.Top sc i0 i0' FdN FdN' νq) (h6 : P.Joint sc i0 i0' νq) (h7 : P.Inputs C₄ C₆ sc i0 i0' FdN FdN' νq)
    (h8 : P.Energy jn) :
    CarrierData X u u' sc i0 i0' FdN FdN' νq C₄ jn CA G0 de de' l C₆ :=
  ⟨P.Wp, P.Wq, P.pN, P.pI, P.qN, P.qI, P.pF, P.qF, P.S, P.T, P.f, P.χ, P.ν', P.m₀, P.top, P.A₀, P.τ, P.Q, P.Qi,
    P.eP, P.eQ, P.L, P.j, P.lam, P.c, P.Cm, P.σ, P.Lw, P.Ll, P.Ll', h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1,
    h1.2.2.2.2.1, h1.2.2.2.2.2, h2, h3, h4, h5, h6, h7, h8⟩
end Formalism.L2.SG.Pf.Carrier
