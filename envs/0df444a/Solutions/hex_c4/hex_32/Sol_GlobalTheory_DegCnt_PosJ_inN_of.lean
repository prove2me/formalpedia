-- Prove2me | solution 1 for GlobalTheory.DegCnt.PosJ.inN_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:47:03.526609+00:00
-- url     : https://prove2.me/submissions/da3cd16d-6e7a-4c4d-aad0-e4c1d77e37b0

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_2f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeadingMinorsProdDenominatorUnitriangularFactors
import Definitions.hex_86.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesPairingStabilizerBlockDiagonal
import Definitions.hex_8b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagLatticesNearUnderStabiliser
import Theorems.hex_d1.hex_73.Thm_GlobalTheory_DegCnt_PosJ_B_symm0
import Theorems.hex_99.hex_ef.Thm_GlobalTheory_DegCnt_PosJ_vec_sub_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.PosJ
open GlobalTheory.HL Matrix Formalism.MainNotions.S.Loc
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ}
variable (N : NF H r)
omit [NumberField K] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.DegCnt.PosJ
theorem _root_.solution (F : FlagD H r) {j : ℕ} (hj : j ≤ r) (s : V ≃ₗ[K] V) (hiso : ∀ x y, H.B (s x) (s y) = H.B x y)
    {S : Matrix (Fin j) (Fin j) K} (hS : IsUni S) (hs : ∀ a, s (ej F hj a) = vec (ej F hj) S a)
    (hfix : ∀ a : Fin r, j ≤ (a : ℕ) → s (F.e a.castSucc) = F.e a.castSucc)
    (hp : ∀ y, (∀ a, H.B y (ej F hj a) = 0) → s y - y ∈ F.X) : F.InN (s : V →ₗ[K] V) := by
  refine ⟨hiso, s.bijective, fun a => ?_, fun y hy => hp y fun a => B_symm0 H (hy (Fin.castLE hj a))⟩
  by_cases ha : (a : ℕ) < j
  · have := vec_sub_mem F hj hS ⟨a, ha⟩
    rwa [← hs] at this
  · rw [LinearEquiv.coe_coe, hfix a (not_lt.1 ha), sub_self]; exact Submodule.zero_mem _
end GlobalTheory.DegCnt.PosJ
