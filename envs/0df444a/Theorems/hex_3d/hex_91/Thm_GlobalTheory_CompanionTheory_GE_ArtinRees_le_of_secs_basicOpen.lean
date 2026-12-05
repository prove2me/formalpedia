-- Prove2me | Theorems.hex_3d.hex_91.Thm_GlobalTheory_CompanionTheory_GE_ArtinRees_le_of_secs_basicOpen
-- name    : GlobalTheory.CompanionTheory.GE.ArtinRees.le_of_secs_basicOpen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:59:59.14535+00:00
-- url     : https://prove2.me/theorems/3d9197af-5760-501c-aca2-e3280f5e755e
-- title:
--   Artin Rees: le of secs basic Open
-- statement:
--   The Artin Rees construction uses the le of secs basic Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArtinReesSubobject.lean#L36-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArtinReesSubobject.lean#L36-L55

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_e0.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecsMapArrow
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_d7.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectPullbackSections
import Definitions.hex_0c.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesSubobject
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.ArtinRees
variable {X : Scheme.{0}}

theorem GlobalTheory.CompanionTheory.GE.ArtinRees.le_of_secs_basicOpen {E : X.Modules} (S T : Subobject E) (t : Set X.affineOpens)
    (ht : ∀ x : X, ∃ U ∈ t, x ∈ (U : X.Opens))
    (h : ∀ U ∈ t, ∀ f : Γ(X, (U : X.Opens)), secs S (X.basicOpen f) ⊆ secs T (X.basicOpen f)) :
    S ≤ T := by sorry
