-- Prove2me | Theorems.hex_00.hex_c7.Thm_Formalism_L2_Pj_CurveLoc_phiZ_polX
-- name    : Formalism.L2.Pj.CurveLoc.phiZ_polX
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:32:47.634388+00:00
-- url     : https://prove2.me/theorems/00c7aac7-10e8-5f96-871b-942e60586e5a
-- title:
--   Curve Loc: phi Z pol X
-- statement:
--   The Curve Loc construction uses the phi Z pol X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CurveLoc.lean#L87-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CurveLoc.lean#L87-L99

import Definitions.hex_7e.hex_c8.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveComp
import Definitions.hex_5a.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveCountA
import Definitions.hex_6a.hex_23.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLoc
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps ReciprocityTheory.ChartRestriction.G.Geo.Tor TensorProduct
open Formalism.L2.Pj.CurveLoc
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
  (N : ℕ) {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
variable {Ω : Type} [CommRing Ω] [Algebra B.KO Ω] (gF : X.Forms →ₐ[B.KO] Ω)

theorem Formalism.L2.Pj.CurveLoc.phiZ_polX {Pw : MvPolynomial (Fin N) B.KO} {k : ℕ} (hPw : Pw.IsHomogeneous k) :
    phiZ X la N Ω gF w (polX X la N w Pw) =
      invS X la N w gF ^ k * psiZ X la N w gF (MvPolynomial.aeval (fun i => gF (X.inc wL (w i))) Pw) := by sorry
