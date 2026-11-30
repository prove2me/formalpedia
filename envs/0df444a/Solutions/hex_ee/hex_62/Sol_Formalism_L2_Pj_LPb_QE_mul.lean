-- Prove2me | solution 1 for Formalism.L2.Pj.LPb.QE_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:06:41.590352+00:00
-- url     : https://prove2.me/submissions/e4e9b642-83bb-4357-a0e8-5f71ead60ec7

import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_d3.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_LevelPb
import Theorems.hex_a6.hex_d7.Thm_Formalism_L2_Pj_LPb_map_JK
import Theorems.hex_b0.hex_08.Thm_Formalism_L2_Pj_LPb_JK_mul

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
open NumberField IsDedekindDomain Formalism.BasicNotions Polynomial ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Pointwise
open Formalism.L2.Pj.LPb
variable (D : D7)
namespace Formalism.L2.Pj.LPb
theorem _root_.solution (p : ℕ) (e : ℤ) (hp : (p : ℤ) ∣ e ^ 2 - e + mE D) (hc : IsCoprime (1 - 2 * e) (p : ℤ)) :
    QE D p e * QE D p (1 - e) = Ideal.span {(p : 𝓞 D.host.E)} := by
  rw [← map_JK, ← map_JK, ← Ideal.map_mul, JK_mul D p e hp hc, Ideal.map_span, Set.image_singleton, map_natCast]
end Formalism.L2.Pj.LPb
