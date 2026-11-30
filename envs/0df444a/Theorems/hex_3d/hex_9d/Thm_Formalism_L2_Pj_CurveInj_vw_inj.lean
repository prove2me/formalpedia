-- Prove2me | Theorems.hex_3d.hex_9d.Thm_Formalism_L2_Pj_CurveInj_vw_inj
-- name    : Formalism.L2.Pj.CurveInj.vw_inj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:10:10.840136+00:00
-- url     : https://prove2.me/theorems/3d9d7625-aaef-5bcd-9edb-cf54d0d79489
-- title:
--   Curve Inj: vw inj
-- statement:
--   The Curve Inj construction uses the vw inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CurveInj.lean#L45-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CurveInj.lean#L45-L58

import Definitions.hex_cb.hex_7a.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveOpen
import Definitions.hex_f9.hex_b0.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveInj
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
open Formalism.L2.Pj.CurveInj
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
  (N : ℕ) {ι : Type} (Ω : ι → Type) [∀ Z, CommRing (Ω Z)] [∀ Z, Algebra B.KO (Ω Z)]
  (gF : ∀ Z, X.Forms →ₐ[B.KO] Ω Z)

theorem Formalism.L2.Pj.CurveInj.vw_inj (u : WeightFamilies.Wt D j) (hinj : ∀ F : B.Cusp j u, (∀ Z, gF Z (X.inc u F) = 0) → F = 0)
    {g : Rp X la N} (hg : g ∈ Vw X la N u) (h0 : ∀ Z, rzMap X la N (Ω Z) (gF Z) g = 0) : g = 0 := by sorry
