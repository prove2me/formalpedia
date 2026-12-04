-- Prove2me | Theorems.hex_06.hex_eb.Thm_GroundTheory_PAdicHodge_galoisTiltEquiv_fixes_iff
-- name    : GroundTheory.PAdicHodge.galoisTiltEquiv_fixes_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:42:43.116981+00:00
-- url     : https://prove2.me/theorems/06eb3201-9ceb-5b7e-9574-8f1d9cd116ea
-- title:
--   PAdic Hodge: galois Tilt Equiv fixes iff
-- statement:
--   The PAdic Hodge construction uses the galois Tilt Equiv fixes iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FontaineWintenberger.lean#L63-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FontaineWintenberger.lean#L63-L70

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

theorem GroundTheory.PAdicHodge.galoisTiltEquiv_fixes_iff (L : IntermediateField K C) [FiniteDimensional K L]
    (σ : Ω ≃ₐ[K] Ω) :
    (∀ y : Ω♭, (y : C♭) ∈ tiltIntermediateField p L → galoisTiltEquiv K C p σ y = y) ↔
      (∀ x : Ω, (x : C) ∈ L → σ x = x) := by sorry
