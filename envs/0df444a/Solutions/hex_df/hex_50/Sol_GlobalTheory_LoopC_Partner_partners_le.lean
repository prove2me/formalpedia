-- Prove2me | solution 1 for GlobalTheory.LoopC.Partner.partners_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:33:09.88248+00:00
-- url     : https://prove2.me/submissions/6688ff4a-427a-47c3-a3fb-fb5e7c58c6d1

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_a5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPartnerLift
import Definitions.hex_fc.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdxNOneMulAbsNorm
import Definitions.hex_44.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountTermsGramClassOverSublatticeStatement
import Definitions.hex_c0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneLeProdReal
import Theorems.hex_64.hex_39.Thm_Formalism_MainNotions_WHyp_Wsp
import Theorems.hex_b3.hex_6b.Thm_Formalism_MainNotions_finrank_hS
import Theorems.hex_9e.hex_45.Thm_Formalism_MainNotions_mem_orth_iff
import Theorems.hex_97.hex_b3.Thm_GlobalTheory_LoopC_FrameDet_main
import Theorems.hex_21.hex_f1.Thm_GlobalTheory_LoopC_Partner_UUE_eq
import Theorems.hex_51.hex_83.Thm_GlobalTheory_LoopC_Partner_UU_le
import Theorems.hex_f7.hex_ed.Thm_GlobalTheory_LoopC_Partner_cntCl_mono
import Theorems.hex_c4.hex_44.Thm_GlobalTheory_LoopC_Partner_det_seen_le
import Theorems.hex_c5.hex_ca.Thm_GlobalTheory_LoopC_Partner_exists_partner_lift
import Theorems.hex_d0.hex_0a.Thm_GlobalTheory_LoopC_Partner_final_arith
import Theorems.hex_8d.hex_b5.Thm_GlobalTheory_LoopC_Partner_finrank_orth_le
import Theorems.hex_75.hex_76.Thm_GlobalTheory_LoopC_Partner_frame_mem_of_XS
import Theorems.hex_f9.hex_15.Thm_GlobalTheory_LoopC_Partner_mem_seen
import Theorems.hex_23.hex_9e.Thm_GlobalTheory_LoopC_Partner_rk_seen
import Theorems.hex_5f.hex_9c.Thm_GlobalTheory_LoopC_Partner_seen_le_L0X
import Theorems.hex_48.hex_b8.Thm_GlobalTheory_LoopC_Partner_sizes
import Theorems.hex_95.hex_20.Thm_GlobalTheory_LoopC_Partner_sup_inf_orth
import Theorems.hex_8e.hex_ea.Thm_GlobalTheory_Mass_RowPerp_main
import Theorems.hex_4c.hex_56.Thm_GlobalTheory_T_count_terms_gramClass_over_sublattice
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.Partner
open Formalism.MainNotions.S.Cnt GlobalTheory.Mass
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem solution : ∀ Cg cb Cu cT CT C0 A : ℝ, ∃ C : ℝ, ∀ (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word) (C' Cl : ℝ), 1 ≤ Cl → Formalism.MainNotions.S.UnitaryVolumeMass.PartnerCountBound D large₂ u u' C' Cl Cg cb Cu cT CT C0 A C := by
  intro Cg cb Cu cT CT C0 A
  obtain ⟨C₀, hC₀⟩ := GlobalTheory.T.count_terms_gramClass_over_sublattice Cg cb Cu cT CT C0 A
  refine ⟨max (max C₀ 37) CT, ?_⟩
  intro D large₂ u u' C' Cl hCl hHyp F0 he hz Λ hΛ F' hterm hgen hrel Z hZ
  have hCC₀ : C₀ ≤ max (max C₀ 37) CT := (le_max_left _ _).trans (le_max_left _ _)
  have hC37 : (37 : ℝ) ≤ max (max C₀ 37) CT := (le_max_right _ _).trans (le_max_left _ _)
  have hCT : CT ≤ max (max C₀ 37) CT := le_max_right _ _
  have hHyp' := hHyp
  obtain ⟨⟨hS0, -, -⟩, hSt, -⟩ := hHyp'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hTr, -, -⟩ := hS0
  obtain ⟨hr, -, -, hT3, hT3', -, -, hg0, hg1, -, -, -, -⟩ := hSt
  have hb : 1 ≤ large₂.sc.b := by
    show 1 ≤ Real.exp (large₂.sc.x ^ large₂.sc.eps)
    exact Real.one_le_exp (Real.rpow_nonneg (by linarith [large₂.sc.one_lt_alt]) _)
  have hTu : ((Tu D u : ℕ) : ℝ) ≤ large₂.sc.b ^ (CT * (D.R.m : ℝ)) := (hTr u).2
  have hTu' : ((Tu D u' : ℕ) : ℝ) ≤ large₂.sc.b ^ (CT * (D.R.m : ℝ)) := (hTr u').2
  have hT1 : (1 : ℝ) ≤ (Tu D u : ℕ) := by exact_mod_cast (by omega : 1 ≤ Tu D u)
  have hT1' : (1 : ℝ) ≤ (Tu D u' : ℕ) := by exact_mod_cast (by omega : 1 ≤ Tu D u')
  have hTne : ((Tu D u : ℕ) : D.host.E) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hTne' : ((Tu D u' : ℕ) : D.host.E) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hg : gS D ≠ 0 := by
    unfold gS
    exact Nat.mul_ne_zero hg0.ne_zero hg1.ne_zero
  have hk1 : 1 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
  have hΛ' := hΛ
  obtain ⟨-, ⟨hlat, huni, hlift, -⟩, hXS⟩ := hΛ'
  have hterm' := hterm
  obtain ⟨⟨hlift', -, hG'⟩, -, hXS'⟩ := hterm'
  have hfr : ∀ b, frame (lf D F0) b ∈ Λ := frame_mem_of_XS (lf D F0) hlift hXS
  have hfr' : ∀ b, frame F' b ∈ Λ := frame_mem_of_XS F' hlift' hXS'
  have hUUE : UUE Λ (lf D F0) F' = Xplus (lf D F0) ⊔ Xplus F' := UUE_eq (lf D F0) F' hlift hlift' hfr hfr'
  have hW : WHyp D (lf D F0) (Wsp D) := Formalism.MainNotions.WHyp_Wsp D u (by omega) (lf D F0) he hz
  have hRP := GlobalTheory.Mass.RowPerp.main D u F0 he hz
  have hPD := hRP.1.1
  have hInt := (hRP.2 Λ hΛ).1
  have hsz := sizes (D := D) hb (by linarith) hCT hr hT1 hT1' hTu hTu' (ZhatL (lf D F0) F')
  have hszZ := sizes (D := D) hb (by linarith) hCT hr hT1 hT1' hTu hTu' Z
  have hHle : Hp Λ (lf D F0) F' ≤ orth (hS D) (Xplus (lf D F0)) := by
    intro x hx
    unfold Hp at hx
    rw [Formalism.MainNotions.mem_orth_iff] at hx ⊢
    intro y hy
    apply hx y
    show y ∈ UUE Λ (lf D F0) F'
    rw [hUUE]
    exact Submodule.mem_sup_left hy
  have hbot : (Xplus (lf D F0) ⊔ Xplus F') ⊓ orth (hS D) (Xplus (lf D F0) ⊔ Xplus F') = ⊥ :=
    sup_inf_orth (lf D F0).fl F'.fl hG'
  have hHX : Hp Λ (lf D F0) F' ⊓ Xsp (lf D F0) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
    have hx3 : x ∈ (Xplus (lf D F0) ⊔ Xplus F') ⊓ orth (hS D) (Xplus (lf D F0) ⊔ Xplus F') := by
      refine Submodule.mem_inf.2 ⟨Submodule.mem_sup_left ?_, ?_⟩
      · exact (le_sup_left : (lf D F0).fl.X ≤ (lf D F0).fl.X ⊔ Submodule.span D.host.E {(lf D F0).fl.z}) hx2
      · rw [← hUUE]
        exact hx1
    rw [hbot] at hx3
    exact hx3
  have hfinV := Formalism.MainNotions.finrank_hS D
  have horth := finrank_orth_le (lf D F0).fl F'.fl hG' hTne hTne'
  have hHpfin : finrank D.host.E (Hp Λ (lf D F0) F') + 2 * (D.R.rS + 1) ≤ finrank D.host.E (hS D).V := by
    unfold Hp
    rw [hUUE]
    exact horth
  have hThle : ∀ (F'' : Fg D ((Tu D u' : ℕ) : D.host.E)) (β : (hS D).V ≃ₗ[D.host.E] (hS D).V),
      Th Λ (lf D F0) F' F'' β ≤ Hp Λ (lf D F0) F' := by
    intro F'' β x hx
    unfold Th at hx
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.1 hx
    unfold ThPairs at hp
    exact (Submodule.mem_prod.1 (Submodule.mem_inf.1 (Submodule.mem_inf.1 hp).1).1).1
  have hThEq : ∀ (F'' : Fg D ((Tu D u' : ℕ) : D.host.E)) (β : (hS D).V ≃ₗ[D.host.E] (hS D).V),
      s0 Λ (lf D F0) F' F'' β D.R.k = 1 → Th Λ (lf D F0) F' F'' β = Hp Λ (lf D F0) F' := by
    intro F'' β hs
    unfold s0 at hs
    refine Submodule.eq_of_le_of_finrank_le (hThle F'' β) ?_
    omega
  by_cases hne : (Partners D Λ (lf D F0) F' Z).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have h0 : cntPartners D Λ (lf D F0) F' Z = 0 := by
      unfold cntPartners cntCl
      rw [hne]
      simp
    rw [h0]
    simp
  obtain ⟨F₁, -, -, -, β₁, -, hs₁⟩ := hne
  have hrank : finrank D.host.E (Hp Λ (lf D F0) F') = D.R.k - 1 := by
    have hE := hThEq F₁ β₁ hs₁
    unfold s0 at hs₁
    rw [hE] at hs₁
    omega
  have hsub : Partners D Λ (lf D F0) F' Z ⊆
      FrSet D Λ (lf D F0) ((Tu D u' : ℕ) : D.host.E) Z (seen D (lf D F0) (Thp Λ (lf D F0) F')) := by
    rintro F'' ⟨hterm'', hgen'', hZ'', β, hpair, hs⟩
    refine ⟨hterm'', hZ'', ?_⟩
    have hterm3 := hterm''
    obtain ⟨⟨hlift'', -, hG''⟩, -, hXS''⟩ := hterm3
    have hfr'' : ∀ b, frame F'' b ∈ Λ := frame_mem_of_XS F'' hlift'' hXS''
    have hTh := hThEq F'' β hs
    intro w hw
    rw [mem_seen] at hw ⊢
    obtain ⟨x, hx, hxw⟩ := hw
    have hxΛ : x ∈ Λ := (Submodule.mem_inf.1 hx).1
    have hxH : x ∈ Hp Λ (lf D F0) F' := (Submodule.mem_inf.1 hx).2
    have hxT : x ∈ Th Λ (lf D F0) F' F'' β := by rw [hTh]; exact hxH
    obtain ⟨y, hy, hxy⟩ := exists_partner_lift hg (lf D F0) F' F'' β hlift hlift' hlift'' hfr hfr' hfr''
      hG'' hgen'' hpair hxΛ hxT
    refine ⟨y, hy, ?_⟩
    have := Submodule.add_mem _ hxw hxy
    rwa [sub_add_sub_cancel] at this
  have hPL0 : seen D (lf D F0) (Thp Λ (lf D F0) F') ≤ L0X D Λ (lf D F0) :=
    seen_le_L0X (lf D F0) (Hp Λ (lf D F0) F') hHle
  have hrk : rkW D (seen D (lf D F0) (Thp Λ (lf D F0) F')) = D.R.k - 1 := by
    rw [← hrank]
    exact rk_seen (lf D F0) hlat hW (Hp Λ (lf D F0) F') hHle hHX
  have hXle : Xplus (lf D F0) ≤ spanE (hS D) (UU Λ (lf D F0) F') := by
    show Xplus (lf D F0) ≤ UUE Λ (lf D F0) F'
    rw [hUUE]
    exact le_sup_left
  have hnd : spanE (hS D) (UU Λ (lf D F0) F') ⊓ orth (hS D) (spanE (hS D) (UU Λ (lf D F0) F')) = ⊥ := by
    show UUE Λ (lf D F0) F' ⊓ orth (hS D) (UUE Λ (lf D F0) F') = ⊥
    rw [hUUE]
    exact hbot
  have hdet : detW D (seen D (lf D F0) (Thp Λ (lf D F0) F')) ≤ NG Λ (lf D F0) F' :=
    det_seen_le (lf D F0) hlat huni hW (fun τ x hx => hPD τ x hx) hInt (UU Λ (lf D F0) F')
      (UU_le (lf D F0) F' hlift hlift') hXle hnd
  have hNG := GlobalTheory.LoopC.FrameDet.main D large₂ u u' C' Cl Cg cb Cu cT CT C0 A hHyp F0 he hz Λ hΛ F' hterm hgen
  have hdetH : detW D (seen D (lf D F0) (Thp Λ (lf D F0) F')) ≤ HHZ D large₂.sc.b (max (max C₀ 37) CT) (ZhatL (lf D F0) F') := by
    rw [hNG] at hdet
    exact hdet.trans hsz.2.2
  have hHh1 : 1 ≤ HHZ D large₂.sc.b (max (max C₀ 37) CT) (ZhatL (lf D F0) F') * HHZ D large₂.sc.b (max (max C₀ 37) CT) Z :=
    one_le_mul_of_one_le_of_one_le hsz.1 hszZ.1
  have hHZ : HHZ D large₂.sc.b (max (max C₀ 37) CT) Z ≤
      HHZ D large₂.sc.b (max (max C₀ 37) CT) (ZhatL (lf D F0) F') * HHZ D large₂.sc.b (max (max C₀ 37) CT) Z :=
    le_mul_of_one_le_left (by linarith [hszZ.1]) hsz.1
  have hZ'le : HHZ D large₂.sc.b (max (max C₀ 37) CT) (ZhatL (lf D F0) F') ≤
      HHZ D large₂.sc.b (max (max C₀ 37) CT) (ZhatL (lf D F0) F') * HHZ D large₂.sc.b (max (max C₀ 37) CT) Z :=
    le_mul_of_one_le_right (by linarith [hsz.1]) hszZ.1
  have hDeH : max 1 (detW D (seen D (lf D F0) (Thp Λ (lf D F0) F'))) ≤
      HHZ D large₂.sc.b (max (max C₀ 37) CT) (ZhatL (lf D F0) F') * HHZ D large₂.sc.b (max (max C₀ 37) CT) Z :=
    max_le hHh1 (hdetH.trans hZ'le)
  have hDe3 : max 1 (detW D (seen D (lf D F0) (Thp Λ (lf D F0) F'))) ≤
      (HHZ D large₂.sc.b (max (max C₀ 37) CT) (ZhatL (lf D F0) F') * HHZ D large₂.sc.b (max (max C₀ 37) CT) Z) ^ 3 :=
    hDeH.trans (le_self_pow₀ hHh1 (by norm_num))
  have hcnt := hC₀ (max (max C₀ 37) CT) hCC₀ D large₂ u u' C' Cl hCl hHyp F0 he hz Λ hΛ Z hZ 1 le_rfl hk1
    (seen D (lf D F0) (Thp Λ (lf D F0) F')) hPL0 hrk
    (max 1 (detW D (seen D (lf D F0) (Thp Λ (lf D F0) F'))))
    (HHZ D large₂.sc.b (max (max C₀ 37) CT) (ZhatL (lf D F0) F') * HHZ D large₂.sc.b (max (max C₀ 37) CT) Z)
    (le_max_left _ _) (le_max_right _ _) hHZ hDe3
  have hN0 : 0 ≤ NT D u := by unfold NT; positivity
  have hN : NT D u ≤ HHZ D large₂.sc.b (max (max C₀ 37) CT) (ZhatL (lf D F0) F') * HHZ D large₂.sc.b (max (max C₀ 37) CT) Z :=
    (hsz.2.1 : NT D u ≤ _).trans hZ'le
  have hfin := final_arith (f := D.R.f) hr hN0 hN (le_max_left _ _) hDeH hC37
  calc (cntPartners D Λ (lf D F0) F' Z : ℝ≥0∞)
      ≤ (cntCl (FrSet D Λ (lf D F0) ((Tu D u' : ℕ) : D.host.E) Z (seen D (lf D F0) (Thp Λ (lf D F0) F')))
          (TEqv D Λ (lf D F0)) : ℝ≥0∞) := by
        unfold cntPartners
        exact_mod_cast cntCl_mono hsub _
    _ ≤ _ := hcnt
    _ ≤ _ := ENNReal.ofReal_le_ofReal hfin
