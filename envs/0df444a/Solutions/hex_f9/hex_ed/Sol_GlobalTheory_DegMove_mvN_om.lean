-- Prove2me | solution 1 for GlobalTheory.DegMove.mvN_om
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:47:03.522391+00:00
-- url     : https://prove2.me/submissions/6ffb7665-b2f8-4a92-8b66-a1131d848ecf

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_0a.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AdaptSelf
import Definitions.hex_a4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsHermFramePairNormalFormMovedByIsometry
import Theorems.hex_2b.hex_6a.Thm_GlobalTheory_DegMove_mv_latL
import Theorems.hex_34.hex_36.Thm_GlobalTheory_DegMove_mvN_Ref
import Theorems.hex_bb.hex_c7.Thm_GlobalTheory_DegMove_mvN_Gam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt GlobalTheory.DegAsm
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.DegMove
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ} {s : V ≃ₗ[K] V}
variable (hs : s ∈ isomGrp H) (N : NF H r)
namespace GlobalTheory.DegMove
theorem _root_.solution (Λ : Submodule (𝓞 K) V) : (mvN hs N).om (s • Λ) = N.om Λ := by
  unfold NF.om GlobalTheory.HL.invVol
  have e : latL (mvN hs N).F (mvN hs N).F' (s • Λ) = s • latL N.F N.F' Λ := mv_latL hs _ _ Λ
  rw [e, mvN_Ref, mvN_Gam, mvN_Gam, Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj s).injective,
    Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj s).injective]
end GlobalTheory.DegMove
