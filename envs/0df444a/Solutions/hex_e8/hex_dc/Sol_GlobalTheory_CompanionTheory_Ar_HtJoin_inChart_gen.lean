-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HtJoin.inChart_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:51:11.467911+00:00
-- url     : https://prove2.me/submissions/c94a892f-c15f-442e-9e19-3912573f9298

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_d8.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModelNonempty
import Definitions.hex_7f.hex_6b.Def_Development_WeilBound_CoreStatements_VolumeEquality_RegularFunctionChartAdjoin
import Definitions.hex_36.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueDominatingMapStatement
import Definitions.hex_01.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsNormalisationStatement
import Definitions.hex_91.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteExtensionCoordsCompare
import Theorems.hex_8d.hex_fd.Thm_SheetDecomposition_BBase_mem_regAt_gen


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
theorem _root_.solution {ξ : Spec (CommRingCat.of Ω) ⟶ X} (hg : IsCptGen ξ) {ι : Type} {v : ι → Ω} {c : ι} (hc : v c ≠ 0) :
    InChart ξ v c ⟨genPt ξ, specializes_rfl⟩ :=
  ⟨hc, fun _ => SheetDecomposition.BBase.mem_regAt_gen hg _⟩
end GlobalTheory.CompanionTheory.Ar.HtJoin
