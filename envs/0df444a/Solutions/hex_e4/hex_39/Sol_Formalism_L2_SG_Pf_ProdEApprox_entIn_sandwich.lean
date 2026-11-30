-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ProdEApprox.entIn_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:31:44.522903+00:00
-- url     : https://prove2.me/submissions/87c0e24f-04b1-4db0-a5d7-f5a64bfc769f

import Mathlib
import Definitions.hex_eb.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxClose
import Definitions.hex_23.hex_06.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_EntInSandwich
import Theorems.hex_f7.hex_5b.Thm_Formalism_L2_SG_Pf_ProdEApprox_entIn_mul_left
import Theorems.hex_03.hex_ef.Thm_Formalism_L2_SG_Pf_ProdEApprox_entIn_mul_right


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
open Formalism.MainNotions.S.Loc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {sig : E →ₐ[F] E}
  {p : HeightOneSpectrum (𝓞 F)} {L : LocAt F E sig p} {n : ℕ}
namespace Formalism.L2.SG.Pf.ProdEApprox
theorem _root_.solution {P Q X : Matrix (Fin n) (Fin n) L.Ep} {sP sQ c : L.Fp}
    (hP : ∀ i j, algebraMap L.Fp L.Ep sP * P i j ∈ L.O) (hQ : ∀ i j, algebraMap L.Fp L.Ep sQ * Q i j ∈ L.O)
    (hX : EntIn (latS L (sP * (sQ * c))) X) : EntIn (latS L c) (P * X * Q) :=
  entIn_mul_right hQ (entIn_mul_left hP hX)
end Formalism.L2.SG.Pf.ProdEApprox
