-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_starProj_congr_693d67595866
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:09:13.802883+00:00
-- url     : https://prove2.me/submissions/7d62de6e-fbba-4c21-b323-23d76a85cd05

import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_de.hex_f4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowE
import Definitions.hex_cc.hex_29.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowF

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
theorem _root_.solution {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {A B : Submodule ℂ V}
    (h : A = B) (iA : A.HasOrthogonalProjection) (iB : B.HasOrthogonalProjection) (x : V) :
    A.starProjection x = B.starProjection x := by
  subst h; rfl
end Formalism.BasicNotions.Examples₂.NZ
