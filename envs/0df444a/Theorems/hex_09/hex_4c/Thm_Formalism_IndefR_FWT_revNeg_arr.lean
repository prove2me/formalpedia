-- Prove2me | Theorems.hex_09.hex_4c.Thm_Formalism_IndefR_FWT_revNeg_arr
-- name    : Formalism.IndefR.FWT.revNeg_arr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:42:45.387984+00:00
-- url     : https://prove2.me/theorems/094cc528-8411-5b65-bdac-7c82c6f02057
-- title:
--   FWT: rev Neg arr
-- statement:
--   The FWT construction uses the rev Neg arr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ExistsChosenExtremalVector.lean#L87-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ExistsChosenExtremalVector.lean#L87-L92

import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.FWT
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.Datum Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {n : ℕ} (ε : Fin n → Bool)
variable {ε}

theorem Formalism.IndefR.FWT.revNeg_arr {p : ℕ} (hp : p ≤ n) (h : ∀ a, ε a = decide ((a : ℕ) < p)) (c : Fin n) :
    (revNeg ε (arr (nNeg ε) c) : ℕ) = if (c : ℕ) < n - p then p + c else c - (n - p) := by sorry
