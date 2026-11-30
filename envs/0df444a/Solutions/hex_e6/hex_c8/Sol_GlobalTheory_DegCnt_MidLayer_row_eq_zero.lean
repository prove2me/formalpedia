-- Prove2me | solution 1 for GlobalTheory.DegCnt.MidLayer.row_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:30:54.379131+00:00
-- url     : https://prove2.me/submissions/7644fe39-a6e2-4d0f-ac6d-6c90e7146575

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
import Theorems.hex_98.hex_b5.Thm_GlobalTheory_DegCnt_MidLayer_isotropicMeet_le_jointSpan
import Theorems.hex_82.hex_b4.Thm_GlobalTheory_DegCnt_MidLayer_sub_mem_wSp
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a8.hex_d4.Thm_Formalism_HermitianLatticeCounting_P_isotropicMeet_le_jointSpan
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d6.hex_a1.Thm_GlobalTheory_HermLat_mem_perp_iff
import Theorems.hex_4c.hex_94.Thm_GlobalTheory_UnipStab_mem_R
import Theorems.hex_d3.hex_9b.Thm_GlobalTheory_UnipStab_mem_fixing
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


section
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
namespace GlobalTheory.DegCnt.MidLayer
section Lattice
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
end Lattice
section Ideals
variable {K : Type} [Field K] [NumberField K]
variable [StarRing K]
end Ideals
section Geometry
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  {H : HermSpace K V} {r : ℕ} (N : NF H r)
private theorem geo_lemma {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {H : HermSpace K V} {r : ℕ} (N : NF H r) (hc : IsCompl N.Wt N.Pi) (hw : wSp N.F N.F' = N.Wt ⊔ II N.F N.F')
    {s : V ≃ₗ[K] V} (hs : s ∈ N.ZI) (y : V) : s y - y ∈ II N.F N.F' := by
  obtain ⟨hR1, hfW⟩ := Subgroup.mem_inf.1 hs
  obtain ⟨hR, -⟩ := Subgroup.mem_inf.1 hR1
  have hiso : ∀ x y : V, H.B (s x) (s y) = H.B x y := by
    have h1 := ((GlobalTheory.UnipStab.mem_R N s).1 hR).1
    unfold FlagD.InN at h1
    simpa using h1.1
  have hd := sub_mem_wSp N hR1 y
  rw [hw, Submodule.mem_sup] at hd
  obtain ⟨w, hwW, i, hiI, hwi⟩ := hd
  have hIV : ∀ i ∈ II N.F N.F', ∀ u ∈ N.Wt, H.B i u = 0 := by
    intro i hi u hu
    have hu2 : u ∈ GlobalTheory.HermLat.perp H (V0 N.F N.F' ⊔ N.Ist) := hu
    have hu' := (GlobalTheory.HermLat.mem_perp_iff H _ u).1 hu2 i (Submodule.mem_sup_left (isotropicMeet_le_jointSpan N.F N.F' hi))
    rw [← H.herm, hu', star_zero]
  have hwP : w ∈ N.Pi := by
    show w ∈ GlobalTheory.HermLat.perp H N.Wt
    rw [GlobalTheory.HermLat.mem_perp_iff]
    intro u hu
    have hsu : s u = u := (GlobalTheory.UnipStab.mem_fixing N _ s).1 hfW u hu
    have e1 : H.B (s y - y) u = 0 := by
      rw [map_sub, LinearMap.sub_apply, ← hiso y u, hsu, sub_self]
    have e2 : w = (s y - y) - i := by rw [← hwi]; abel
    rw [e2, map_sub, LinearMap.sub_apply, e1, hIV i hiI u hu, sub_self]
  have hw0 : w = 0 := Submodule.disjoint_def.1 hc.disjoint w hwW hwP
  rw [← hwi, hw0, zero_add]
  exact hiI
end Geometry
end GlobalTheory.DegCnt.MidLayer
end

set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.MidLayer
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  {H : HermSpace K V} {r : ℕ} (N : NF H r)
omit [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.DegCnt.MidLayer
theorem _root_.solution (hc : IsCompl N.Wt N.Pi) (hw : wSp N.F N.F' = N.Wt ⊔ II N.F N.F')
    {s : V ≃ₗ[K] V} (hs : s ∈ N.ZI) (a : Fin r) : row N a s = 0 := by
  unfold row
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact geo_lemma N hc hw hs (N.ist a)
end GlobalTheory.DegCnt.MidLayer
