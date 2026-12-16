-- Prove2me | Theorems.hex_06.hex_9e.Thm_GlobalTheory_DatTransport_perO_apply_mem
-- name    : GlobalTheory.DatTransport.perO_apply_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T16:40:37.165559+00:00
-- url     : https://prove2.me/theorems/069e65db-4c47-549e-a48a-40a58d73301a
-- title:
--   Dat Transport: per O apply mem
-- statement:
--   The Dat Transport construction uses the per O apply mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDatumInvarianceSupportTransportFrames.lean#L48-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDatumInvarianceSupportTransportFrames.lean#L48-L84

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_75.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumInvarianceSupportTransportFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DatTransport
variable {E : Type} [Field E] [NumberField E] [StarRing E] {a b : ℕ}

theorem GlobalTheory.DatTransport.perO_apply_mem (AA : Submodule (𝓞 E) E) (q : Ideal (𝓞 E)) [q.IsPrime]
    (hAA : AA ≤ Formalism.HermitianLatticesTheory.localization₂ q (1 : Submodule (𝓞 E) E)) (M : Submodule (𝓞 E) (Sp E a)) (M' : Submodule (𝓞 E) (Sp E b))
    (w : HomE E a b) (hw : w ∈ Formalism.HermitianLatticesTheory.localization₂ q (perO AA M M')) :
    ∀ y ∈ Formalism.HermitianLatticesTheory.localization₂ q M, w y ∈ Formalism.HermitianLatticesTheory.localization₂ q M' := by sorry
