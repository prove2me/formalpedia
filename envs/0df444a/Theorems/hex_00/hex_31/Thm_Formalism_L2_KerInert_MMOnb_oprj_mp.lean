-- Prove2me | Theorems.hex_00.hex_31.Thm_Formalism_L2_KerInert_MMOnb_oprj_mp
-- name    : Formalism.L2.KerInert.MMOnb.oprj_mp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:18:54.242491+00:00
-- url     : https://prove2.me/theorems/0031a789-96b5-55c4-94c6-9868df75586b
-- title:
--   MMOnb: oprj mp
-- statement:
--   The MMOnb construction uses the oprj mp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L946-L1017
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L946-L1017

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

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

theorem Formalism.L2.KerInert.MMOnb.oprj_mp (s : Fin k → ℕ) (hs : ∀ i, Nat.Coprime (s i) p) (hsm : ∀ i, (s i : D.host.E) * e i ∈ AAs D)
    (hu : ∀ i, 0 < u i ∧ ¬ (p : ℤ) ∣ (u i).num ∧ ¬ p ∣ (u i).den ∧
      Algebra.trace D.host.K D.host.E (e i * D.host.conj (e i)) = ((u i : ℚ) : D.host.K))
    (w : D.host.E) (hw : w ∈ AAs D) : ∃ t : ℕ, Nat.Coprime t p ∧ (t : D.host.E) * oprj D e u w ∈ AAs D := by sorry
