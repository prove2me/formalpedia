-- Prove2me | solution 1 for GlobalTheory.T.existsUnique_host_aut_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:27:24.036706+00:00
-- url     : https://prove2.me/submissions/2098e99f-c6d2-4f62-a503-da4546c4012f

import Mathlib
import Definitions.hex_e1.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueHostAutEmbedding
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_90.hex_58.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueHostAutEmbeddingStatement
import Theorems.hex_2a.hex_73.Thm_GlobalTheory_CompanionTheory_Ar_HostAutTrans_existsUnique_hostAut_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [IsGalois ℚ E] (τ τ' : E →+* ℂ), τ (H.rt : E) = H.rt0 → τ' (H.rt : E) = H.rt0 → ∃! g : HostAut H, τ' = τ.comp g.σ.toRingHom := by
  first | exact @GlobalTheory.CompanionTheory.Ar.HostAutTrans.existsUnique_hostAut_comp | exact GlobalTheory.CompanionTheory.Ar.HostAutTrans.existsUnique_hostAut_comp | (intros; apply GlobalTheory.CompanionTheory.Ar.HostAutTrans.existsUnique_hostAut_comp <;> assumption)
end _root_.GlobalTheory.T
