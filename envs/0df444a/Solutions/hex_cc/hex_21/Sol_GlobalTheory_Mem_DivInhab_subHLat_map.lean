-- Prove2me | solution 1 for GlobalTheory.Mem.DivInhab.subHLat_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:10:25.561931+00:00
-- url     : https://prove2.me/submissions/36cf18fc-c000-4397-8124-2568583451c8

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_4d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordMapBasisFun
import Definitions.hex_22.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeEmbeddingMemUnitGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DivInhab
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace GlobalTheory.Mem.DivInhab
theorem _root_.solution (A : HLat K) (U : Submodule K A.V) {d : ℕ} (c : Module.Basis (Fin d) K U)
    (Y : InfinitePlace K → Matrix (Fin d) (Fin d) ℂ) :
    (subHLat A U c Y).L.map (U.subtype.restrictScalars (𝓞 K)) = A.L ⊓ U.restrictScalars (𝓞 K) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, y.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨x, h2⟩, h1, rfl⟩
end GlobalTheory.Mem.DivInhab
