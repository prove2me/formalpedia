-- Prove2me | solution 1 for GlobalTheory.NormSum.Compare.IntLev.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:13:01.389133+00:00
-- url     : https://prove2.me/submissions/584429d8-5af5-4480-96af-aef4f8185192

import Mathlib
import Definitions.hex_6d.hex_03.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_LogQdLeRd
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_aa.hex_37.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsSmallSpherical
import Definitions.hex_e2.hex_50.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IntegralCoordinatesNorm
import Definitions.hex_2c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTermsNormsIndependentRepresenta
import Definitions.hex_bc.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTotallyComplexExt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open GlobalTheory.NormSum GlobalTheory.IndefiniteRowSideFullHecke.IntegralCoordinatesNorm
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Compare
namespace GlobalTheory.NormSum.Compare
namespace IntLev
theorem _root_.solution {G G' : D7 → ℕ → Prop} (hG : ∀ D Q, G' D Q → G D Q) (h : IntLev G) : IntLev G' := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun D N B L Q hs => ?_⟩
  obtain ⟨S, del, h1, h2, h3⟩ := h D N B L Q hs
  exact ⟨S, del, h1, fun δ t0 l _ Q' hQ => h2 δ t0 l Q' (hG D Q' hQ), h3⟩
end IntLev
end GlobalTheory.NormSum.Compare
