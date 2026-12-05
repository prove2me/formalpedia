-- Prove2me | Theorems.hex_42.hex_7c.Thm_Formalism_L2_KerInert_MMOnb_oprj_orth
-- name    : Formalism.L2.KerInert.MMOnb.oprj_orth
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:18:54.644477+00:00
-- url     : https://prove2.me/theorems/427c087b-7d29-5be0-a2ab-2554136e10e9
-- title:
--   MMOnb: oprj orth
-- statement:
--   The MMOnb construction uses the oprj orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L921-L932
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L921-L932

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMOnb
variable {D : D7}
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.FrobeniusOrbits
variable (D : D7) (p : ℕ) [hp : Fact p.Prime] {k : ℕ} (e : Fin k → D.host.E)
variable (u : Fin k → ℚ)
variable {D e u}

theorem Formalism.L2.KerInert.MMOnb.oprj_orth (h2 : ∀ i j, i ≠ j → Algebra.trace D.host.K D.host.E (e i * D.host.conj (e j)) = 0)
    (hu : ∀ i, 0 < u i ∧ Algebra.trace D.host.K D.host.E (e i * D.host.conj (e i)) = ((u i : ℚ) : D.host.K))
    (w : D.host.E) (j : Fin k) : Algebra.trace D.host.K D.host.E (oprj D e u w * D.host.conj (e j)) = 0 := by sorry
