-- Prove2me | solution 1 for GlobalTheory.IndexVolume.groupSet_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:47:21.370845+00:00
-- url     : https://prove2.me/submissions/40fdae8a-7391-41f7-9f0c-d26556010b03

import Mathlib
import Definitions.hex_bf.hex_0b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_GLVolumeIndex
import Definitions.hex_bb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableSetPreSingleton

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndexVolume
open MeasureTheory Matrix Finset ValuativeRel
open Formalism.MainNotions.ZetaProductPairs (qE zetaProd idxPar Lpair)
open GlobalTheory.IndefiniteRowSideFullHecke.GLVolumeIndex
open scoped Classical
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.IndexVolume
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] {H : Subgroup (GL n 𝒪[F])}
    (hH : princ 𝒪[F] n ≤ H) : groupSet H = pre (bar H) := by
  ext x
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k.val, rfl, k, hk, rfl⟩
  · rintro ⟨A, rfl, k, hk, h⟩
    obtain ⟨k', hk', e⟩ := exists_mem_of_red hH hk h.symm
    exact ⟨k', hk', by rw [e]⟩
end GlobalTheory.IndexVolume
