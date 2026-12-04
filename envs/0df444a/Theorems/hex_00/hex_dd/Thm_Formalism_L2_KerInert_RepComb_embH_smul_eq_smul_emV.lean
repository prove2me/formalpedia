-- Prove2me | Theorems.hex_00.hex_dd.Thm_Formalism_L2_KerInert_RepComb_embH_smul_eq_smul_emV
-- name    : Formalism.L2.KerInert.RepComb.embH_smul_eq_smul_emV
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:18:50.637515+00:00
-- url     : https://prove2.me/theorems/00dd1fcc-97a3-56bf-b441-7f12c8b77c03
-- title:
--   Rep Comb: emb H smul eq smul em V
-- statement:
--   The Rep Comb construction uses the emb H smul eq smul em V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepComb.lean#L281-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepComb.lean#L281-L288

import Definitions.hex_bb.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepComb
import Definitions.hex_35.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntEasy
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_2e.hex_4f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ExistsIntegralMulOrderElement
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_b1.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepComb
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {a b : ℕ}

theorem Formalism.L2.KerInert.RepComb.embH_smul_eq_smul_emV (δ : ℂ) (c : 𝓞 D.host.K) (t : D.host.E) (x : Formalism.L2.Col.HomE D.host.E a b) :
    embH (ι := D.what₂.Tau) (fun τ => TaylorLogMetric.embT D τ) δ (((((c : 𝓞 D.host.K) : D.host.K) : D.host.E) * t) • x) =
      (δ * D.host.φ₀ (((c : D.host.K) : D.host.E))) • KS.emV (t • matH x) := by sorry
