-- Prove2me | Theorems.hex_18.hex_7f.Thm_GroundTheory_PAdicHodge_isAlgClosed_iff_isAlgClosed_tilt_of_isAlgClosed
-- name    : GroundTheory.PAdicHodge.isAlgClosed_iff_isAlgClosed_tilt_of_isAlgClosed
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:42:28.44848+00:00
-- url     : https://prove2.me/theorems/187f4194-832a-55e5-9c9f-3d548d0d3831
-- title:
--   PAdic Hodge: is Alg Closed iff is Alg Closed tilt of is Alg Closed
-- statement:
--   The PAdic Hodge construction uses the is Alg Closed iff is Alg Closed tilt of is Alg Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FontaineWintenberger.lean#L30-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FontaineWintenberger.lean#L30-L52

import Mathlib
import Definitions.hex_31.hex_5e.Def_GroundTheory_PAdicHodge_FWGalois
import Definitions.hex_5c.hex_fc.Def_GroundTheory_PAdicHodge_FWCharP
import Definitions.hex_72.hex_51.Def_GroundTheory_PAdicHodge_FontaineWintenberger
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
variable {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [NontriviallyNormedField C] [IsUltrametricDist C] [NormedAlgebra K C] [IsAlgClosed C]
variable {p : ℕ} [Fact p.Prime] [IsPerfectoidField K p] [IsPerfectoidField C p]
local notation "K♭" => Tilt K NormedField.valuation (normInteger K) normInteger_integers p
local notation "C♭" => Tilt C NormedField.valuation (normInteger C) normInteger_integers p
local notation "Ω" => algebraicClosure K C
local notation "Ω♭" => algebraicClosure K♭ C♭
variable (C)
include C

theorem GroundTheory.PAdicHodge.isAlgClosed_iff_isAlgClosed_tilt_of_isAlgClosed : IsAlgClosed K ↔ IsAlgClosed K♭ := by sorry
