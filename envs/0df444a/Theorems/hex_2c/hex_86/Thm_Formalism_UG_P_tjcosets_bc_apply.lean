-- Prove2me | Theorems.hex_2c.hex_86.Thm_Formalism_UG_P_tjcosets_bc_apply
-- name    : Formalism.UG.P.tjcosets_bc_apply
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T17:33:40.971928+00:00
-- url     : https://prove2.me/theorems/2c864935-b293-448e-a661-0edfd4e7ebfa
-- title:
--   P: tjcosets bc apply
-- statement:
--   The P construction uses the tjcosets bc apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SatakeDualWeyl/AdelicIwasawaHecke/TjcosetsLoc.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SatakeDualWeyl/AdelicIwasawaHecke/TjcosetsLoc.lean#L47-L50

import Definitions.hex_ad.hex_f0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_TjcosetsFF
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_a5.hex_5c.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_TjcosetsLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.UG Formalism.UG.P
open Formalism.UG
variable {L : Type} [Field L]

theorem Formalism.UG.P.tjcosets_bc_apply {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (n : ℕ)
    (g : GL (Fin n) A) (a b : Fin n) :
    ((bc (n := Fin n) φ g : GL (Fin n) B) : Matrix (Fin n) (Fin n) B) a b = φ ((g : Matrix (Fin n) (Fin n) A) a b) := by sorry
