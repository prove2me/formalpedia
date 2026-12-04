-- Prove2me | Theorems.hex_2b.hex_82.Thm_GlobalTheory_CompanionTheory_RestT_IsOpFam_rep_mul
-- name    : GlobalTheory.CompanionTheory.RestT.IsOpFam.rep_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:21:50.984752+00:00
-- url     : https://prove2.me/theorems/2b82a8b3-3cad-55ab-9e1b-3cc8c1bfd74a
-- title:
--   Is Op Fam: rep mul
-- statement:
--   The Is Op Fam construction uses the rep mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsFixedOfFinset.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsFixedOfFinset.lean#L49-L52

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_d2.hex_48.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsFixedOfFinset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AutMult
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RestT
variable {G X H : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {δ : G →* (X →L[ℂ] X)} {ρ : G →* (H →L[ℂ] H)} {A : X → X → (H →L[ℂ] H)}

theorem GlobalTheory.CompanionTheory.RestT.IsOpFam.rep_mul (hA : IsOpFam δ ρ A) (hi : IsIsotypic δ ρ) (g : G) (y ξ : X) :
    ρ g * A y ξ = A (δ g y) ξ := by sorry
