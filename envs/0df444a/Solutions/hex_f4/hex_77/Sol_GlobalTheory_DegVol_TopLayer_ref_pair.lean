-- Prove2me | solution 1 for GlobalTheory.DegVol.TopLayer.ref_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:38:46.388659+00:00
-- url     : https://prove2.me/submissions/545545c7-0020-4598-8c5d-0ac00b7338d2

import Mathlib
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_8b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagLatticesNearUnderStabiliser
import Definitions.hex_d1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordOfMemXa
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsBlockOfFrame
import Theorems.hex_6f.hex_d5.Thm_GlobalTheory_DegCnt_NFGeom_z_mem_Wn
import Theorems.hex_d6.hex_a1.Thm_GlobalTheory_HermLat_mem_perp_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegVol GlobalTheory.DegVol.TopLayer
open Formalism.HermitianLatticeCounting.P GlobalTheory.DegCnt.NFGeom GlobalTheory.DegCnt.PosJ
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : HermSpace K V} {r : ℕ} (N : NF H r)
variable {N}
variable (N)
variable {N}
variable [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (N) (L : Submodule (𝓞 K) V)
namespace GlobalTheory.DegVol.TopLayer
theorem _root_.solution {y : V} (hy : y ∈ N.F.X ⊔ N.F'.X ⊔ N.Ist) (A : Submodule (𝓞 K) K)
    (h1 : ∀ a : Fin r, ∀ t ∈ N.aa a, t * H.B (N.F.e a.castSucc) y ∈ A)
    (h2 : ∀ a : Fin r, a.val < N.j → ∀ t ∈ N.aa a, t * H.B (N.F'.e a.castSucc) y ∈ A)
    (h3 : ∀ a : Fin r, N.j ≤ a.val → ∀ t ∈ ipow N.𝔡 ((r : ℤ) - a.val), t * H.B (N.ist a) y ∈ A)
    {x : V} (hx : x ∈ N.Ref L) : H.B x y ∈ A := by
  let φ : V →ₗ[𝓞 K] K := (H.B.flip y).restrictScalars (𝓞 K)
  have hWn : ∀ w ∈ N.Wn, H.B w y = 0 := fun w hw =>
    (GlobalTheory.HermLat.mem_perp_iff H (N.F.X ⊔ N.F'.X ⊔ N.Ist) w).1 hw y hy
  have hline : ∀ (A' : Submodule (𝓞 K) K) (v : V), (∀ t ∈ A', t * H.B v y ∈ A) →
      line A' v ≤ A.comap φ := by
    intro A' v hv
    rintro _ ⟨t, ht, rfl⟩
    rw [Submodule.mem_comap]
    change H.B ((LinearMap.toSpanSingleton K V v) t) y ∈ A
    rw [LinearMap.toSpanSingleton_apply, map_smul H.B, LinearMap.smul_apply, smul_eq_mul]
    exact hv t ht
  have hP0 : N.P0 ≤ A.comap φ := by
    unfold NF.P0
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · exact iSup_le fun a => hline _ _ (h1 a)
    · exact iSup_le fun a => iSup_le fun ha => hline _ _ (h2 a ha)
    · refine hline _ _ fun t _ => ?_
      rw [hWn _ (NFGeom.z_mem_Wn N), mul_zero]
      exact A.zero_mem
    · exact iSup_le fun a => iSup_le fun ha => hline _ _ (h3 a ha)
  have hRef : N.Ref L ≤ A.comap φ := by
    unfold NF.Ref
    refine sup_le hP0 fun w hw => ?_
    rw [Submodule.mem_comap]
    change H.B w y ∈ A
    rw [hWn w (Submodule.mem_inf.1 hw).2]
    exact A.zero_mem
  exact hRef hx
end GlobalTheory.DegVol.TopLayer
