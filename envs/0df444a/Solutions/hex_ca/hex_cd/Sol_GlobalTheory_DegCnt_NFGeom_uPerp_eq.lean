-- Prove2me | solution 1 for GlobalTheory.DegCnt.NFGeom.uPerp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:05:10.628077+00:00
-- url     : https://prove2.me/submissions/10db5e3f-d22d-4af9-b8f8-3789a5537dae

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_aa.hex_6b.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExistsHasLeadingCoeffOfMemSpanBelow
import Definitions.hex_af.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SameBlockAppend
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Theorems.hex_d5.hex_d3.Thm_GlobalTheory_DegCnt_NFGeom_proj_apply
import Theorems.hex_12.hex_57.Thm_GlobalTheory_DegCnt_NFGeom_proj_mem
import Theorems.hex_50.hex_11.Thm_GlobalTheory_DegCnt_NFGeom_mem_perp_sup
import Theorems.hex_ff.hex_0b.Thm_GlobalTheory_DegCnt_NFGeom_II_le_uPerp
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_00.hex_cc.Thm_Formalism_HermitianLatticeCounting_P_B_swap0
import Theorems.hex_66.hex_fe.Thm_Formalism_HermitianLatticeCounting_P_X_iso
import Theorems.hex_34.hex_aa.Thm_Formalism_HermitianLatticeCounting_P_perp_sup
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d6.hex_a1.Thm_GlobalTheory_HermLat_mem_perp_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks


section
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open Formalism.HermitianLatticeCounting.P
noncomputable section
namespace GlobalTheory.DegCnt.NFGeom
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : HermSpace K V} {r : ℕ} (N : NF H r)
open NumberField in
open scoped Pointwise ENNReal Classical in
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : _root_.Formalism.HermitianLatticeCounting.S6.HermSpace K V} {r : ℕ} (N : _root_.GlobalTheory.DegCnt.NF H r) in
private theorem sub_proj_mem_perp_Ist (y : V) :
    y - _root_.GlobalTheory.DegCnt.NFGeom.proj N y ∈ _root_.GlobalTheory.HermLat.perp H N.Ist := by
  rw [_root_.GlobalTheory.HermLat.mem_perp_iff]
  intro u hu
  have hle : N.Ist ≤
      LinearMap.ker (H.B (y - _root_.GlobalTheory.DegCnt.NFGeom.proj N y)) := by
    unfold _root_.GlobalTheory.DegCnt.NF.Ist
    rw [Submodule.span_le]
    rintro _ ⟨b, hb, rfl⟩
    have hb' : N.j ≤ b.val := hb
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, LinearMap.sub_apply,
      _root_.GlobalTheory.DegCnt.NFGeom.proj_apply, map_sum, LinearMap.sum_apply]
    simp_rw [map_smul, LinearMap.smul_apply, N.ist_e _ _ hb']
    simp [hb']
  exact LinearMap.mem_ker.1 (hle hu)
end GlobalTheory.DegCnt.NFGeom
namespace GlobalTheory.DegCnt
end GlobalTheory.DegCnt
end
end

set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open Formalism.HermitianLatticeCounting.P
noncomputable section
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.NFGeom
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : HermSpace K V} {r : ℕ} (N : NF H r)
open NumberField
open scoped Pointwise ENNReal Classical
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : _root_.Formalism.HermitianLatticeCounting.S6.HermSpace K V} {r : ℕ} (N : _root_.GlobalTheory.DegCnt.NF H r)
namespace GlobalTheory.DegCnt.NFGeom
namespace _root_.GlobalTheory.DegCnt.NFGeom
theorem _root_.solution :
    _root_.GlobalTheory.HermLat.uPerp N.F N.F' =
      N.Wn ⊔ _root_.Formalism.HermitianLatticeCounting.S6.II N.F N.F' := by
  apply le_antisymm
  · intro v hv
    unfold _root_.GlobalTheory.HermLat.uPerp at hv
    have hp := _root_.GlobalTheory.DegCnt.NFGeom.proj_mem N v
    have hp' := hp
    unfold _root_.Formalism.HermitianLatticeCounting.S6.II at hp'
    obtain ⟨hpX, hpX'⟩ := Submodule.mem_inf.1 hp'
    refine Submodule.mem_sup.2 ⟨v - _root_.GlobalTheory.DegCnt.NFGeom.proj N v, ?_,
      _root_.GlobalTheory.DegCnt.NFGeom.proj N v, hp, sub_add_cancel _ _⟩
    unfold _root_.GlobalTheory.DegCnt.NF.Wn
    rw [_root_.GlobalTheory.DegCnt.NFGeom.mem_perp_sup]
    refine ⟨?_, sub_proj_mem_perp_Ist N v⟩
    rw [_root_.GlobalTheory.HermLat.mem_perp_iff] at hv ⊢
    intro u hu
    have h0 : H.B u (_root_.GlobalTheory.DegCnt.NFGeom.proj N v) = 0 :=
      _root_.Formalism.HermitianLatticeCounting.P.perp_sup H (fun s hs => _root_.Formalism.HermitianLatticeCounting.P.X_iso _ hs hpX) (fun s hs => _root_.Formalism.HermitianLatticeCounting.P.X_iso _ hs hpX') u hu
    rw [map_sub, LinearMap.sub_apply, hv u hu, _root_.Formalism.HermitianLatticeCounting.P.B_swap0 H h0, sub_zero]
  · refine sup_le (fun v hv => ?_) (_root_.GlobalTheory.DegCnt.NFGeom.II_le_uPerp N)
    unfold _root_.GlobalTheory.DegCnt.NF.Wn at hv
    rw [_root_.GlobalTheory.DegCnt.NFGeom.mem_perp_sup] at hv
    unfold _root_.GlobalTheory.HermLat.uPerp
    exact hv.1
end _root_.GlobalTheory.DegCnt.NFGeom
end GlobalTheory.DegCnt.NFGeom
