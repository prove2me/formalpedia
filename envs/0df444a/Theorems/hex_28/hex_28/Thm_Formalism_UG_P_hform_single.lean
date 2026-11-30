-- Prove2me | Theorems.hex_28.hex_28.Thm_Formalism_UG_P_hform_single
-- name    : Formalism.UG.P.hform_single
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T22:24:34.846886+00:00
-- url     : https://prove2.me/theorems/28288a7a-f74e-446e-becb-006d16cad57a
-- title:
--   P: hform single
-- statement:
--   The P construction uses the hform single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SatakeDualWeyl/AdelicIwasawaHecke/Bridge.lean#L35-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SatakeDualWeyl/AdelicIwasawaHecke/Bridge.lean#L35-L46

import Definitions.hex_c4.hex_72.Def_Formalism_SatakeDualWeyl_StatementB
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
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

theorem Formalism.UG.P.hform_single {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
    (σ : A →+* A) (J : Matrix n n A) (i j : n) :
    Formalism.UG.hform σ J (Pi.single i 1) (Pi.single j 1) = J i j := by sorry
