-- Prove2me | solution 1 for GlobalTheory.T.span_sections_all_affines_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:01:43.492052+00:00
-- url     : https://prove2.me/submissions/01b9d742-9ded-44bf-b563-dcae98cce7f1

import Mathlib
import Definitions.hex_95.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpanSectionsAllAffinesOfCover
import Mathlib
import Definitions.hex_d9.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KerOpsComm
import Definitions.hex_7e.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpanSectionsAllAffinesOfCoverStatement
import Theorems.hex_5e.hex_7b.Thm_GlobalTheory_CompanionTheory_GE_UV_span_range_app_eq_top_of_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X : AlgebraicGeometry.Scheme.{0}} {ι : Type} [Finite ι] {F : ι → X.Modules} {G : X.Modules}, (∀ i, (F i).IsQuasicoherent) → G.IsQuasicoherent → ∀ (φ : ∀ i, F i ⟶ G), (∀ x : X, ∃ U : X.affineOpens, x ∈ (U : X.Opens) ∧ Submodule.span Γ(X, U) (⋃ i, Set.range ((φ i).app U)) = ⊤) → ∀ (U : X.affineOpens), Submodule.span Γ(X, U) (⋃ i, Set.range ((φ i).app U)) = ⊤ := by
  first | exact @GlobalTheory.CompanionTheory.GE.UV.span_range_app_eq_top_of_local | exact GlobalTheory.CompanionTheory.GE.UV.span_range_app_eq_top_of_local | (intros; apply GlobalTheory.CompanionTheory.GE.UV.span_range_app_eq_top_of_local <;> assumption)
end _root_.GlobalTheory.T
