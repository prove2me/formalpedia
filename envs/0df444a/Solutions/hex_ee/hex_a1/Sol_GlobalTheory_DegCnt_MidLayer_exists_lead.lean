-- Prove2me | solution 1 for GlobalTheory.DegCnt.MidLayer.exists_lead
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:52:43.035453+00:00
-- url     : https://prove2.me/submissions/ea428878-bc64-4af5-9f48-8661773f581a

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_b9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvVolEqInfMulSupAndMono
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormTerminalDeterminantStatement
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefiniteThetaLatticeLeFixedIndexBoundStatement
import Definitions.hex_62.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnramStatement
import Definitions.hex_aa.hex_6b.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExistsHasLeadingCoeffOfMemSpanBelow
import Definitions.hex_3c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarInvVolumeMiddleLayerEichlerLe
import Theorems.hex_8f.hex_86.Thm_GlobalTheory_DegCnt_MidLayer_star_mem_ipow
import Theorems.hex_99.hex_31.Thm_GlobalTheory_DegCnt_MidLayer_ist_orth_Xa
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b8.hex_db.Thm_Formalism_HermitianLatticeCounting_P_Xa_le_X
import Theorems.hex_42.hex_46.Thm_Formalism_HermitianLatticeCounting_P_e_mem_X
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_43.hex_78.Thm_GlobalTheory_DegCnt_Absorb_star_mem_ipow
import Theorems.hex_02.hex_97.Thm_GlobalTheory_DegCnt_InnerLat_e_mem_X
import Theorems.hex_94.hex_90.Thm_GlobalTheory_UnipStab_e_mem_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.MidLayer
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  {H : HermSpace K V} {r : ℕ} (N : NF H r)
omit [FiniteDimensional K V]
namespace GlobalTheory.DegCnt.MidLayer
theorem _root_.solution {Λ : Submodule (𝓞 K) V} (hF : IsFrame N.F Λ N.aa) {a : Fin r} (ha : N.j ≤ a.val)
    {t : K} (ht : t ∈ N.aa a) : ∃ x ∈ Λ ⊓ rs (𝓞 K) N.F.X, H.B (N.ist a) x = t ∧
      ∀ b : Fin r, a < b → H.B (N.ist b) x = 0 := by
  have hst : star t ∈ N.aa a := star_mem_ipow N.𝔡_ne N.𝔡_star _ ht
  obtain ⟨hF1, -⟩ := hF
  rw [← hF1 a] at hst
  unfold GlobalTheory.HermLat.lead at hst
  rw [Submodule.mem_comap] at hst
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hst
  have hzX : z ∈ N.F.Xa a.val := by simpa using hz
  have e0 : (LinearMap.toSpanSingleton K V (N.F.e a.castSucc)).restrictScalars (𝓞 K) (star t) =
      star t • N.F.e a.castSucc := by simp [LinearMap.toSpanSingleton_apply]
  rw [e0] at hyz
  have hy' : y = star t • N.F.e a.castSucc - z := by rw [← hyz]; abel
  have hab' : ∀ b : Fin r, a < b → a.val ≤ b.val := fun b hab => le_of_lt hab
  refine ⟨y, Submodule.mem_inf.2 ⟨hy, ?_⟩, ?_, ?_⟩
  · show y ∈ N.F.X
    rw [hy']
    exact sub_mem (Submodule.smul_mem _ _ (Formalism.HermitianLatticeCounting.P.e_mem_X N.F a)) (Formalism.HermitianLatticeCounting.P.Xa_le_X N.F _ hzX)
  · rw [hy', map_sub, map_smulₛₗ, ist_orth_Xa N ha le_rfl hzX, ← H.herm (N.F.e a.castSucc),
      N.ist_e a a ha, if_pos rfl]
    simp only [star_one, smul_eq_mul, mul_one, sub_zero]
    rw [starRingEnd_apply, star_star]
  · intro b hab
    have hb := ha.trans (hab' b hab)
    rw [hy', map_sub, map_smulₛₗ, ist_orth_Xa N hb (hab' b hab) hzX, ← H.herm (N.F.e a.castSucc),
      N.ist_e a b hb, if_neg (ne_of_lt hab)]
    simp
end GlobalTheory.DegCnt.MidLayer
