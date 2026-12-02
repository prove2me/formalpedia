-- Prove2me | solution 1 for Formalism.L2.Herm.TwChJointS.Uloc_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:59:37.754948+00:00
-- url     : https://prove2.me/submissions/39f4fe1c-25fb-4376-9455-3708586cb271

import Definitions.hex_f8.hex_d0.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSymP
import Definitions.hex_d0.hex_96.Def_Formalism_LocalToGlobal_HermitianColumns_TiedQCHost
import Definitions.hex_2f.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSymAll

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open Formalism Formalism.L2 Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.Forms
namespace _root_.Formalism.L2.Herm.TwChJointS
theorem _root_.solution {D : D7} {inQ : D.what₂.Tup → HeightOneSpectrum (𝓞 D.host.F) → Prop}
    {T : Formalism.L2.Herm.TwChTied D inQ} {H : Formalism.L2.Herm.HermColsCh D} (J : Formalism.L2.Herm.TwChJointS T H) (u : D.what₂.Word)
    (μ : D.what₂.Tup) (i : ℕ) (h1 : 1 ≤ i) (hm : i ≤ D.R.m) (β : T.Ch u μ i) (v : HeightOneSpectrum (𝓞 D.host.F)) (a : Fin 2)
    (hv : (D.host.g a : 𝓞 D.host.F) ∈ v.asIdeal) (hi : i + 1 ≠ D.R.m) :
    (T.lev u μ i h1 hm β).Uloc v = (H.lev u i h1 hm (J.gOf u μ i β)).Uloc v :=
  J.Uloc_off u μ i h1 hm β v (fun hQ => (J.Q_off u μ v hQ).2 a hv) (Or.inl hi)
end _root_.Formalism.L2.Herm.TwChJointS
end Formalism.L2.Forms
