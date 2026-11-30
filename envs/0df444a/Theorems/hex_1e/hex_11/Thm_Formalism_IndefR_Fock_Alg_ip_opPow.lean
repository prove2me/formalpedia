-- Prove2me | Theorems.hex_1e.hex_11.Thm_Formalism_IndefR_Fock_Alg_ip_opPow
-- name    : Formalism.IndefR.Fock.Alg.ip_opPow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:28:50.250742+00:00
-- url     : https://prove2.me/theorems/1e11e466-3da4-5800-80ae-2d2a4e455a73
-- title:
--   Alg: ip op Pow
-- statement:
--   The Alg construction uses the ip op Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L288-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L288-L328

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Datum Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Alg
open Formalism.IndefR.Fock.Sk
variable {ι X : Type} [DecidableEq ι] {Sm : Set (X → ℂ)} {aP aM : ι → (X → ℂ) → (X → ℂ)} {v : X → ℂ}
  {ip : (X → ℂ) → (X → ℂ) → ℂ}

theorem Formalism.IndefR.Fock.Alg.ip_opPow (h : IsCCR Sm aP aM) (hv : v ∈ Sm) (hvac : ∀ i, aM i v = 0) (hs : IsSesq Sm ip)
    (hMP : ∀ i f g, f ∈ Sm → g ∈ Sm → ip (aM i f) g = ip f (aP i g))
    (hPM : ∀ i f g, f ∈ Sm → g ∈ Sm → ip (aP i f) g = ip f (aM i g)) (s : Multiset ι) :
    ∀ β : ι →₀ ℕ, ip (opPow aP (Multiset.toFinsupp s) v) (opPow aP β v) =
      if Multiset.toFinsupp s = β then (fct β : ℂ) * ip v v else 0 := by sorry
