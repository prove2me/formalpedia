-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HtJoin.inChart_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:45:51.668836+00:00
-- url     : https://prove2.me/submissions/6afe1118-46ea-4d47-a85b-9b945a82d658

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_d8.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModelNonempty
import Definitions.hex_7f.hex_6b.Def_Development_WeilBound_CoreStatements_VolumeEquality_RegularFunctionChartAdjoin
import Definitions.hex_36.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueDominatingMapStatement
import Definitions.hex_01.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsNormalisationStatement
import Definitions.hex_91.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteExtensionCoordsCompare

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HtJoin
variable {X Y : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
namespace GlobalTheory.CompanionTheory.Ar.HtJoin
theorem _root_.solution {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ξ' : Spec (CommRingCat.of Ω) ⟶ Y} {p : Cpt ξ} {q : Cpt ξ'}
    (h : IsCtrOf (RingHom.id Ω) p q) {ι : Type} {v : ι → Ω} {d c : ι} (hd : InChart ξ v d p)
    (hc : InChart ξ' v c q) : InChart ξ v c p := by
  have hu : unitAt ξ p (v c / v d) := by
    refine h.2 _ (hd.2 c) ⟨div_ne_zero hc.1 hd.1, h.1 _ (hd.2 c), ?_⟩
    show (v c / v d)⁻¹ ∈ _
    rw [inv_div]
    exact hc.2 d
  refine ⟨hc.1, fun j => ?_⟩
  have e : v j / v c = v j / v d * (v c / v d)⁻¹ := by
    have h1 := hc.1
    have h2 := hd.1
    field_simp
  rw [e]
  exact mul_mem (hd.2 j) hu.2.2
end GlobalTheory.CompanionTheory.Ar.HtJoin
