-- Prove2me | Theorems.hex_2e.hex_f9.Thm_UpperTheory_V_ConeExtensionAcyclic_vert_finite
-- name    : UpperTheory.V.ConeExtensionAcyclic.vert_finite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:18:13.518931+00:00
-- url     : https://prove2.me/theorems/2ef9732a-855e-45b3-9689-30d08816cfe8
-- title:
--   Cone Extension Acyclic: vert finite
-- statement:
--   The Cone Extension Acyclic construction uses the vert finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConvexNerveComplexes/VertFinite.lean#L5-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConvexNerveComplexes/VertFinite.lean#L5-L36

import Definitions.hex_97.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_NerveFaceClosed
import Definitions.hex_f9.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_VertFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set UpperTheory.V.ConeExtensionAcyclic

theorem UpperTheory.V.ConeExtensionAcyclic.vert_finite :
    ∀ {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : Y → E →L[ℝ] ℝ}, LocFin q → ∀ K : Set E, IsCompact K → K ⊆ poly q → {h | h ∈ K ∧ IsVert q h}.Finite := by sorry
