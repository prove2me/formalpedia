-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ProdEApprox.latS_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:32:20.468812+00:00
-- url     : https://prove2.me/submissions/6e6b79ff-dd88-49a9-a309-84bf8bcf95b5

import Mathlib
import Definitions.hex_5c.hex_15.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxAd
import Definitions.hex_70.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxGen
import Definitions.hex_42.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxLoc
import Theorems.hex_bd.hex_ab.Thm_Formalism_L2_SG_Pf_ProdEApprox_latS_mul
import Theorems.hex_fc.hex_7a.Thm_Formalism_L2_SG_Pf_ProdEApprox_latS_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdEApprox
open Formalism.MainNotions.S.Loc PI.StrongApproxE
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {sig : E →ₐ[F] E}
  {p : HeightOneSpectrum (𝓞 F)} (L : LocAt F E sig p)
variable {L}
namespace Formalism.L2.SG.Pf.ProdEApprox
theorem _root_.solution {c : L.Fp} (hc : c ∈ 𝒪[L.Fp]) {x y : L.Ep} (hx : x ∈ latS L c) (hy : y ∈ latS L c) :
    x * y ∈ latS L c := latS_mono hc (latS_mul hx hy)
end Formalism.L2.SG.Pf.ProdEApprox
