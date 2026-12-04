-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_locLe_self_b4bc5d1d8750
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:31:30.091371+00:00
-- url     : https://prove2.me/submissions/80a1712f-f139-43da-a3b2-cb890c0dc327

import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bd.hex_3d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColG
import Definitions.hex_48.hex_a6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowX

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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable (D : D7)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (w : HeightOneSpectrum (𝓞 D.what₂.LL)) {V : Type} [AddCommGroup V] [Module (𝓞 D.what₂.LL) V]
    (A : Submodule (𝓞 D.what₂.LL) V) : DV.LocLe w 0 A A := fun x hx =>
  ⟨1, fun h => w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul, one_smul]; exact hx⟩
end Formalism.BasicNotions.Examples₂.NZ
