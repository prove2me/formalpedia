-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_locLe_zero_iff_a9c63f3a9363
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:39:01.659394+00:00
-- url     : https://prove2.me/submissions/60f056a5-c76e-47b9-a47e-bff8a4609dfb

import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_5b.hex_50.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColB
import Definitions.hex_85.hex_cb.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.MainNotions.G Classical
variable {D : D7} (c : LatCmp D)
variable {c} (N : NuData c)
variable (hspan : ∀ u, Submodule.span D.what₂.LL (DV.MramL D u : Set (D.div.Nu u).V) = ⊤)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module (𝓞 K) V]
    (w : HeightOneSpectrum (𝓞 K)) (A B : Submodule (𝓞 K) V) : DV.LocLe w 0 A B ↔ ∀ x ∈ A, InLoc w B x := by
  unfold DV.LocLe InLoc
  rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
end Formalism.BasicNotions.Examples₂.NZ
