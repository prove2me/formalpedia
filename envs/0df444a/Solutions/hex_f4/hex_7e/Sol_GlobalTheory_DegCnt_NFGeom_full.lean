-- Prove2me | solution 1 for GlobalTheory.DegCnt.NFGeom.full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:23:06.50506+00:00
-- url     : https://prove2.me/submissions/bae62e46-713d-40f1-8b97-13c697ff3b4c

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_aa.hex_6b.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExistsHasLeadingCoeffOfMemSpanBelow
import Definitions.hex_af.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SameBlockAppend
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Theorems.hex_ea.hex_45.Thm_GlobalTheory_DegCnt_NFGeom_Dl_ne
import Theorems.hex_87.hex_2c.Thm_GlobalTheory_DegCnt_NFGeom_e_eq
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_DegCnt_NFGeom_e_mem_II
import Theorems.hex_d5.hex_d3.Thm_GlobalTheory_DegCnt_NFGeom_proj_apply
import Theorems.hex_12.hex_57.Thm_GlobalTheory_DegCnt_NFGeom_proj_mem
import Theorems.hex_90.hex_25.Thm_GlobalTheory_DegCnt_NFGeom_proj_II
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f9.hex_0a.Thm_Formalism_HermitianLatticeCounting_P_B_sum_left
import Theorems.hex_00.hex_cc.Thm_Formalism_HermitianLatticeCounting_P_B_swap0
import Theorems.hex_b2.hex_43.Thm_Formalism_HermitianLatticeCounting_P_Dl_injL
import Theorems.hex_28.hex_df.Thm_Formalism_HermitianLatticeCounting_P_Dl_solveL
import Theorems.hex_77.hex_37.Thm_Formalism_HermitianLatticeCounting_P_Dl_swap
import Theorems.hex_66.hex_fe.Thm_Formalism_HermitianLatticeCounting_P_X_iso
import Theorems.hex_b8.hex_db.Thm_Formalism_HermitianLatticeCounting_P_Xa_le_X
import Theorems.hex_3c.hex_ff.Thm_Formalism_HermitianLatticeCounting_P_Xa_mono
import Theorems.hex_3c.hex_74.Thm_Formalism_HermitianLatticeCounting_P_e_X
import Theorems.hex_1b.hex_b4.Thm_Formalism_HermitianLatticeCounting_P_e_level
import Theorems.hex_2b.hex_98.Thm_Formalism_HermitianLatticeCounting_P_e_mem_Xa
import Theorems.hex_81.hex_bb.Thm_Formalism_HermitianLatticeCounting_P_finrank_compl
import Theorems.hex_cc.hex_3e.Thm_Formalism_HermitianLatticeCounting_P_level_exists
import Theorems.hex_76.hex_43.Thm_Formalism_HermitianLatticeCounting_P_level_mem
import Theorems.hex_86.hex_c9.Thm_Formalism_HermitianLatticeCounting_P_nf_full
import Theorems.hex_de.hex_ce.Thm_Formalism_HermitianLatticeCounting_P_perp_X
import Theorems.hex_b6.hex_3f.Thm_Formalism_HermitianLatticeCounting_P_perp_Xa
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
open NumberField in
open scoped Pointwise ENNReal Classical in
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : _root_.Formalism.HermitianLatticeCounting.S6.HermSpace K V} {r : ℕ} (N : _root_.GlobalTheory.DegCnt.NF H r) in
private theorem F_aniso : N.F.Aniso := by
  intro w hw hww
  by_contra hX
  have hpos := N.posdef (Classical.arbitrary (K →+* ℂ)) w hw hX
  rw [hww, map_zero, Complex.zero_re] at hpos
  exact lt_irrefl _ hpos
open NumberField in
open scoped Pointwise ENNReal Classical in
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : _root_.Formalism.HermitianLatticeCounting.S6.HermSpace K V} {r : ℕ} (N : _root_.GlobalTheory.DegCnt.NF H r) in
private theorem mem_F_Xa_of_mem_F_X_of_B_Ist_eq_zero {y : V} (hy : y ∈ N.F.X)
    (hperp : ∀ u ∈ N.Ist, H.B y u = 0) :
    y ∈ N.F.Xa N.j := by
  have hX : N.F.X = Submodule.span K (Set.range
      (fun a : Fin r => N.F.e a.castSucc)) := by
    unfold _root_.Formalism.HermitianLatticeCounting.S6.FlagD.X _root_.Formalism.HermitianLatticeCounting.S6.FlagD.Xa
    congr 1
    ext v
    simp
  rw [hX, Submodule.mem_span_range_iff_exists_fun] at hy
  obtain ⟨c, hc⟩ := hy
  have hcz : ∀ b : Fin r, N.j ≤ b.val → c b = 0 := by
    intro b hb
    have h1 := hperp (N.ist b) (by
      unfold _root_.GlobalTheory.DegCnt.NF.Ist
      exact Submodule.subset_span ⟨b, hb, rfl⟩)
    rw [← hc, _root_.Formalism.HermitianLatticeCounting.P.B_sum_left] at h1
    simp_rw [N.ist_e _ _ hb] at h1
    simpa using h1
  rw [← hc]
  refine Submodule.sum_mem _ fun a _ => ?_
  by_cases ha : a.val < N.j
  · exact Submodule.smul_mem _ _ (_root_.Formalism.HermitianLatticeCounting.P.e_mem_Xa _ a ha)
  · rw [hcz a (not_lt.1 ha), zero_smul]
    exact Submodule.zero_mem _
open NumberField in
open scoped Pointwise ENNReal Classical in
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : _root_.Formalism.HermitianLatticeCounting.S6.HermSpace K V} {r : ℕ} (N : _root_.GlobalTheory.DegCnt.NF H r) in
private theorem F'_aniso : N.F'.Aniso := by
  intro w hw hww
  have hwX' : ∀ u ∈ N.F'.X, H.B u w = 0 :=
    _root_.Formalism.HermitianLatticeCounting.P.perp_X _ (fun b => hw b.castSucc)
  have hjr : N.j ≤ r + 1 := N.j_le.trans (Nat.le_succ r)
  have hDl' : _root_.Formalism.HermitianLatticeCounting.S6.Dl N.F' N.F N.j hjr
      ≠ 0 := by
    rw [_root_.Formalism.HermitianLatticeCounting.P.Dl_swap]
    exact star_ne_zero.2 (_root_.GlobalTheory.DegCnt.NFGeom.Dl_ne N)
  obtain ⟨x, hx, hxe⟩ := _root_.Formalism.HermitianLatticeCounting.P.Dl_solveL N.F' N.F
    N.j_le hDl'
    (fun b => H.B w (N.F.e (Fin.castLE hjr b)))
  have hxX' : x ∈ N.F'.X := _root_.Formalism.HermitianLatticeCounting.P.Xa_le_X _ _ hx
  have hyF : ∀ a : Fin (r + 1), H.B (N.F.e a) (w - x) = 0 := by
    intro a
    by_cases ha : a.val < N.j
    · apply _root_.Formalism.HermitianLatticeCounting.P.B_swap0
      have h1 := hxe ⟨a.val, ha⟩
      have hcast : Fin.castLE hjr (⟨a.val, ha⟩ : Fin N.j) = a := Fin.ext rfl
      simp only [hcast] at h1
      rw [map_sub, LinearMap.sub_apply, h1, sub_self]
    · rw [_root_.GlobalTheory.DegCnt.NFGeom.e_eq N a (not_lt.1 ha), map_smul,
        LinearMap.smul_apply, map_sub, hw a, _root_.Formalism.HermitianLatticeCounting.P.e_X _ a hxX', sub_zero, smul_zero]
  have hyy : H.B (w - x) (w - x) = 0 := by
    simp only [map_sub, LinearMap.sub_apply]
    rw [hww, hwX' x hxX', _root_.Formalism.HermitianLatticeCounting.P.B_swap0 H (hwX' x hxX'), _root_.Formalism.HermitianLatticeCounting.P.X_iso _ hxX' hxX']
    simp
  have hyX : w - x ∈ N.F.X := F_aniso N (w - x) hyF hyy
  have hpX : _root_.GlobalTheory.DegCnt.NFGeom.proj N (w - x) ∈ N.F.X := by
    have := _root_.GlobalTheory.DegCnt.NFGeom.proj_mem N (w - x)
    unfold _root_.Formalism.HermitianLatticeCounting.S6.II at this
    exact (Submodule.mem_inf.1 this).1
  have hpX' : _root_.GlobalTheory.DegCnt.NFGeom.proj N (w - x) ∈ N.F'.X := by
    have := _root_.GlobalTheory.DegCnt.NFGeom.proj_mem N (w - x)
    unfold _root_.Formalism.HermitianLatticeCounting.S6.II at this
    exact (Submodule.mem_inf.1 this).2
  have hd : w - x - _root_.GlobalTheory.DegCnt.NFGeom.proj N (w - x) = 0 := by
    have hperp := sub_proj_mem_perp_Ist N (w - x)
    rw [_root_.GlobalTheory.HermLat.mem_perp_iff] at hperp
    refine _root_.Formalism.HermitianLatticeCounting.P.Dl_injL _ _ N.j_le (_root_.GlobalTheory.DegCnt.NFGeom.Dl_ne N)
      (mem_F_Xa_of_mem_F_X_of_B_Ist_eq_zero N (Submodule.sub_mem _ hyX hpX) hperp) fun u hu => ?_
    have huX' := _root_.Formalism.HermitianLatticeCounting.P.Xa_le_X _ _ hu
    apply _root_.Formalism.HermitianLatticeCounting.P.B_swap0
    rw [map_sub (H.B u) (w - x), map_sub (H.B u) w x, hwX' u huX', _root_.Formalism.HermitianLatticeCounting.P.X_iso _ huX' hxX',
      _root_.Formalism.HermitianLatticeCounting.P.X_iso _ huX' hpX']
    simp
  have hw' : w = _root_.GlobalTheory.DegCnt.NFGeom.proj N (w - x) + x := by
    rw [← sub_eq_zero, ← hd]
    abel
  rw [hw']
  exact Submodule.add_mem _ hpX' hxX'
open NumberField in
open scoped Pointwise ENNReal Classical in
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : _root_.Formalism.HermitianLatticeCounting.S6.HermSpace K V} {r : ℕ} (N : _root_.GlobalTheory.DegCnt.NF H r) in
private theorem II_inf_F_Xa_eq_bot :
    _root_.Formalism.HermitianLatticeCounting.S6.II N.F N.F' ⊓
      N.F.Xa N.j = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨hII, hXa⟩ := Submodule.mem_inf.1 hx
  unfold _root_.Formalism.HermitianLatticeCounting.S6.II at hII
  rw [Submodule.mem_bot]
  exact _root_.Formalism.HermitianLatticeCounting.P.Dl_injL _ _ N.j_le (_root_.GlobalTheory.DegCnt.NFGeom.Dl_ne N) hXa
    fun u hu => _root_.Formalism.HermitianLatticeCounting.P.X_iso _ (Submodule.mem_inf.1 hII).2 (_root_.Formalism.HermitianLatticeCounting.P.Xa_le_X _ _ hu)
open NumberField in
open scoped Pointwise ENNReal Classical in
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : _root_.Formalism.HermitianLatticeCounting.S6.HermSpace K V} {r : ℕ} (N : _root_.GlobalTheory.DegCnt.NF H r) in
private theorem II_inf_F'_Xa_eq_bot :
    _root_.Formalism.HermitianLatticeCounting.S6.II N.F N.F' ⊓
      N.F'.Xa N.j = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨hII, hXa⟩ := Submodule.mem_inf.1 hx
  unfold _root_.Formalism.HermitianLatticeCounting.S6.II at hII
  rw [Submodule.mem_bot]
  have hjr : N.j ≤ r + 1 := N.j_le.trans (Nat.le_succ r)
  have hDl' : _root_.Formalism.HermitianLatticeCounting.S6.Dl N.F' N.F N.j hjr
      ≠ 0 := by
    rw [_root_.Formalism.HermitianLatticeCounting.P.Dl_swap]
    exact star_ne_zero.2 (_root_.GlobalTheory.DegCnt.NFGeom.Dl_ne N)
  exact _root_.Formalism.HermitianLatticeCounting.P.Dl_injL _ _ N.j_le hDl' hXa
    fun u hu => _root_.Formalism.HermitianLatticeCounting.P.X_iso _ (Submodule.mem_inf.1 hII).1 (_root_.Formalism.HermitianLatticeCounting.P.Xa_le_X _ _ hu)
open NumberField in
open scoped Pointwise ENNReal Classical in
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : _root_.Formalism.HermitianLatticeCounting.S6.HermSpace K V} {r : ℕ} (N : _root_.GlobalTheory.DegCnt.NF H r) in
private theorem F_X_eq_Xa_sup_II :
    N.F.X = N.F.Xa N.j ⊔
      _root_.Formalism.HermitianLatticeCounting.S6.II N.F N.F' := by
  refine le_antisymm (fun y hy => ?_) (sup_le (_root_.Formalism.HermitianLatticeCounting.P.Xa_le_X _ _) (by unfold _root_.Formalism.HermitianLatticeCounting.S6.II; exact inf_le_left))
  have hp := _root_.GlobalTheory.DegCnt.NFGeom.proj_mem N y
  have hperp := sub_proj_mem_perp_Ist N y
  rw [_root_.GlobalTheory.HermLat.mem_perp_iff] at hperp
  have hpX : _root_.GlobalTheory.DegCnt.NFGeom.proj N y ∈ N.F.X := by
    have := hp
    unfold _root_.Formalism.HermitianLatticeCounting.S6.II at this
    exact (Submodule.mem_inf.1 this).1
  exact Submodule.mem_sup.2 ⟨_, mem_F_Xa_of_mem_F_X_of_B_Ist_eq_zero N (Submodule.sub_mem _ hy hpX)
    hperp, _, hp, sub_add_cancel _ _⟩
open NumberField in
open scoped Pointwise ENNReal Classical in
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : _root_.Formalism.HermitianLatticeCounting.S6.HermSpace K V} {r : ℕ} (N : _root_.GlobalTheory.DegCnt.NF H r) in
private theorem mem_F'_Xa_of_mem_F'_X_of_B_Ist_eq_zero {y : V}
    (hy : y ∈ N.F'.X)
    (hperp : ∀ u ∈ N.Ist, H.B y u = 0) :
    y ∈ N.F'.Xa N.j := by
  have hc0 : N.c ≠ 0 := left_ne_zero_of_mul_eq_one N.c_norm
  have hX : N.F'.X = Submodule.span K (Set.range
      (fun a : Fin r => N.F'.e a.castSucc)) := by
    unfold _root_.Formalism.HermitianLatticeCounting.S6.FlagD.X _root_.Formalism.HermitianLatticeCounting.S6.FlagD.Xa
    congr 1
    ext v
    simp
  rw [hX, Submodule.mem_span_range_iff_exists_fun] at hy
  obtain ⟨c, hc⟩ := hy
  have hpair : ∀ a b : Fin r, N.j ≤ b.val →
      H.B (N.F'.e a.castSucc) (N.ist b) =
        if a = b then N.c else 0 := by
    intro a b hb
    by_cases ha : a.val < N.j
    · rw [N.ist_e' a b ha hb]
      have : a ≠ b := fun h => by subst h; omega
      simp [this]
    · rw [N.same a.castSucc (not_lt.1 ha), map_smul,
        LinearMap.smul_apply, N.ist_e _ _ hb]
      split_ifs <;> simp
  have hcz : ∀ b : Fin r, N.j ≤ b.val → c b = 0 := by
    intro b hb
    have h1 := hperp (N.ist b) (by
      unfold _root_.GlobalTheory.DegCnt.NF.Ist
      exact Submodule.subset_span ⟨b, hb, rfl⟩)
    rw [← hc, _root_.Formalism.HermitianLatticeCounting.P.B_sum_left] at h1
    simp_rw [hpair _ _ hb] at h1
    simpa [hc0] using h1
  rw [← hc]
  refine Submodule.sum_mem _ fun a _ => ?_
  by_cases ha : a.val < N.j
  · exact Submodule.smul_mem _ _ (_root_.Formalism.HermitianLatticeCounting.P.e_mem_Xa _ a ha)
  · rw [hcz a (not_lt.1 ha), zero_smul]
    exact Submodule.zero_mem _
open NumberField in
open scoped Pointwise ENNReal Classical in
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : _root_.Formalism.HermitianLatticeCounting.S6.HermSpace K V} {r : ℕ} (N : _root_.GlobalTheory.DegCnt.NF H r) in
private theorem F'_X_eq_Xa_sup_II :
    N.F'.X = N.F'.Xa N.j ⊔
      _root_.Formalism.HermitianLatticeCounting.S6.II N.F N.F' := by
  refine le_antisymm (fun y hy => ?_)
    (sup_le (_root_.Formalism.HermitianLatticeCounting.P.Xa_le_X _ _) (by unfold _root_.Formalism.HermitianLatticeCounting.S6.II; exact inf_le_right))
  have hp := _root_.GlobalTheory.DegCnt.NFGeom.proj_mem N y
  have hperp := sub_proj_mem_perp_Ist N y
  rw [_root_.GlobalTheory.HermLat.mem_perp_iff] at hperp
  have hpX : _root_.GlobalTheory.DegCnt.NFGeom.proj N y ∈ N.F'.X := by
    have := hp
    unfold _root_.Formalism.HermitianLatticeCounting.S6.II at this
    exact (Submodule.mem_inf.1 this).2
  exact Submodule.mem_sup.2 ⟨_, mem_F'_Xa_of_mem_F'_X_of_B_Ist_eq_zero N
    (Submodule.sub_mem _ hy hpX) hperp, _, hp, sub_add_cancel _ _⟩
open NumberField in
open scoped Pointwise ENNReal Classical in
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : _root_.Formalism.HermitianLatticeCounting.S6.HermSpace K V} {r : ℕ} (N : _root_.GlobalTheory.DegCnt.NF H r) in
private theorem mem_F'_Xa_of_mem_II_of_mem_F_Xa {y : V} {a : ℕ}
    (ha : N.j ≤ a)
    (hy : y ∈ _root_.Formalism.HermitianLatticeCounting.S6.II N.F N.F')
    (hya : y ∈ N.F.Xa a) : y ∈ N.F'.Xa a := by
  rw [← _root_.GlobalTheory.DegCnt.NFGeom.proj_II N hy, _root_.GlobalTheory.DegCnt.NFGeom.proj_apply]
  refine Submodule.sum_mem _ fun b hb => ?_
  have hb' : N.j ≤ b.val := (Finset.mem_filter.1 hb).2
  by_cases hba : b.val < a
  · rw [_root_.GlobalTheory.DegCnt.NFGeom.e_eq N b.castSucc hb', smul_smul]
    exact Submodule.smul_mem _ _ (_root_.Formalism.HermitianLatticeCounting.P.e_mem_Xa _ b hba)
  · have h0 : H.B y (N.ist b) = 0 := by
      refine _root_.Formalism.HermitianLatticeCounting.P.perp_Xa _ (fun b' hb'a => ?_) y hya
      rw [N.ist_e _ _ hb']
      have : b' ≠ b := fun h => by subst h; omega
      simp [this]
    rw [h0, zero_smul]
    exact Submodule.zero_mem _
open NumberField in
open scoped Pointwise ENNReal Classical in
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : _root_.Formalism.HermitianLatticeCounting.S6.HermSpace K V} {r : ℕ} (N : _root_.GlobalTheory.DegCnt.NF H r) in
private theorem NFShape_F_F' [FiniteDimensional K V] :
    _root_.Formalism.HermitianLatticeCounting.S6.NFShape N.F N.F' N.j
      N.c := by
  have hc0 : N.c ≠ 0 := left_ne_zero_of_mul_eq_one N.c_norm
  unfold _root_.Formalism.HermitianLatticeCounting.S6.NFShape
  refine ⟨hc0, ?_, ?_, ?_, II_inf_F_Xa_eq_bot N, II_inf_F'_Xa_eq_bot N,
    F_X_eq_Xa_sup_II N, F'_X_eq_Xa_sup_II N, ?_⟩
  · exact _root_.Formalism.HermitianLatticeCounting.P.finrank_compl _ N.j_le _ (F_X_eq_Xa_sup_II N)
      (II_inf_F_Xa_eq_bot N)
  · intro x hx hx0
    have hxX : x ∈ N.F.X := by
      have := hx
      unfold _root_.Formalism.HermitianLatticeCounting.S6.II at this
      exact (Submodule.mem_inf.1 this).1
    obtain ⟨a, al, hl⟩ := _root_.Formalism.HermitianLatticeCounting.P.level_exists _ hxX hx0
    have hja : N.j ≤ a.val := by
      by_contra hlt
      have hmem : x ∈ N.F.Xa N.j :=
        _root_.Formalism.HermitianLatticeCounting.P.Xa_mono _ (by omega) (_root_.Formalism.HermitianLatticeCounting.P.level_mem _ hl)
      have : x ∈ _root_.Formalism.HermitianLatticeCounting.S6.II N.F N.F' ⊓
          N.F.Xa N.j := Submodule.mem_inf.2 ⟨hx, hmem⟩
      rw [II_inf_F_Xa_eq_bot N, Submodule.mem_bot] at this
      exact hx0 this
    refine ⟨a, al, N.c⁻¹ * al, hl, ?_, hja, by field_simp⟩
    have hl' := hl
    unfold _root_.Formalism.HermitianLatticeCounting.S6.FlagD.HasLevel at hl' ⊢
    refine ⟨mul_ne_zero (inv_ne_zero hc0) hl'.1, ?_⟩
    have heq : x - (N.c⁻¹ * al) • N.F'.e a.castSucc =
        x - al • N.F.e a.castSucc := by
      rw [N.same a.castSucc hja, smul_smul]
      congr 2
      field_simp
    rw [heq]
    refine mem_F'_Xa_of_mem_II_of_mem_F_Xa N hja (Submodule.sub_mem _ hx
      (Submodule.smul_mem _ _ (_root_.GlobalTheory.DegCnt.NFGeom.e_mem_II N a hja))) hl'.2
  · intro a ha
    refine ⟨_, _root_.GlobalTheory.DegCnt.NFGeom.e_mem_II N a ha, 1, N.c⁻¹,
      _root_.Formalism.HermitianLatticeCounting.P.e_level _ a, ?_⟩
    unfold _root_.Formalism.HermitianLatticeCounting.S6.FlagD.HasLevel
    refine ⟨inv_ne_zero hc0, ?_⟩
    rw [← _root_.GlobalTheory.DegCnt.NFGeom.e_eq N a.castSucc ha, sub_self]
    exact Submodule.zero_mem _
  · have hlast : N.j ≤ (Fin.last r).val := N.j_le
    unfold _root_.Formalism.HermitianLatticeCounting.S6.FlagD.z
    rw [N.same _ hlast, sub_self]
    exact Submodule.zero_mem _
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
theorem _root_.solution [FiniteDimensional K V] :
    _root_.Formalism.HermitianLatticeCounting.S6.NFFull N.F N.F' N.j
      N.j_le N.c :=
  _root_.Formalism.HermitianLatticeCounting.P.nf_full _ _ (F_aniso N) (F'_aniso N) _ _ _ (NFShape_F_F' N)
end _root_.GlobalTheory.DegCnt.NFGeom
end GlobalTheory.DegCnt.NFGeom
