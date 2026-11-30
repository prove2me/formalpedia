-- Prove2me | Theorems.hex_17.hex_93.Thm_Formalism_L2_Pj_hasse_mem_Hfr
-- name    : Formalism.L2.Pj.hasse_mem_Hfr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:54:44.700801+00:00
-- url     : https://prove2.me/theorems/1793227f-6368-5695-b5f5-9d3ee5438eb0
-- title:
--   Pj: hasse mem Hfr
-- statement:
--   The Pj construction uses the hasse mem Hfr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftSec.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftSec.lean#L66-L71

import Definitions.hex_98.hex_68.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftCurveSt
import Definitions.hex_9d.hex_c3.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftSec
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
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Finset
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
  {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)

theorem Formalism.L2.Pj.hasse_mem_Hfr {u : WeightFamilies.Wt D j} {x : Lw X la w} (hx : x ∈ Hfr X la w u) (β : Idx D j N →₀ ℕ) :
    hasseW X la w β x ∈ Hfr X la w u := by sorry
