-- Prove2me | solution 1 for GlobalTheory.DegCnt.DualPos.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:07:44.382319+00:00
-- url     : https://prove2.me/submissions/ee953aeb-fe30-466c-8f18-152fc76d26f7

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_b0.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairIdealKillsDiscriminantModulesStatement
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_8c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnram
import Definitions.hex_ff.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairSplitTermNearReferenceBySkew
import Theorems.hex_45.hex_30.Thm_GlobalTheory_DegCnt_DualPos_bd_add
import Theorems.hex_0e.hex_8e.Thm_GlobalTheory_DegCnt_DualPos_bd_mono
import Theorems.hex_4d.hex_26.Thm_GlobalTheory_DegCnt_DualPos_bd_self
import Theorems.hex_ef.hex_06.Thm_GlobalTheory_DegCnt_DualPos_smul_le_iff
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_DegCnt_DualPos_B_smul
import Theorems.hex_92.hex_44.Thm_GlobalTheory_DegCnt_DualPos_pair_both
import Theorems.hex_20.hex_51.Thm_GlobalTheory_DegCnt_DualPos_of_dual
import Theorems.hex_6f.hex_3e.Thm_GlobalTheory_DegCnt_DualPos_pr_adj
import Theorems.hex_15.hex_28.Thm_GlobalTheory_DegCnt_DualPos_pr_mem
import Theorems.hex_83.hex_76.Thm_GlobalTheory_DegCnt_DualPos_pr_zero
import Theorems.hex_d0.hex_1c.Thm_GlobalTheory_DegCnt_DualPos_span_perp
import Theorems.hex_0a.hex_fd.Thm_GlobalTheory_DegCnt_DualPos_pr_fix
import Theorems.hex_bb.hex_c1.Thm_GlobalTheory_DegCnt_DualPos_exists_skew
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_da.hex_ce.Thm_GlobalTheory_DegCnt_Monomial_B_smul
import Theorems.hex_a5.hex_ab.Thm_GlobalTheory_HermLat_mem_dual_iff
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
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.DualPos
variable {R K V : Type} [CommRing R] [Field K] [StarRing K] [Algebra R K] [AddCommGroup V] [Module K V]
  [Module R V] [IsScalarTower R K V]
namespace GlobalTheory.DegCnt.DualPos
theorem _root_.solution (H : HermSpace K V) {J : Type} [Fintype J] [DecidableEq J] (e f : J → V)
    (hef : ∀ a b, H.B (e a) (f b) = if a = b then 1 else 0) (hee : ∀ a b, H.B (e a) (e b) = 0)
    (hff : ∀ a b, H.B (f a) (f b) = 0) (P A M Λ : Submodule R V) (Pi : Submodule K V)
    (hPi : Submodule.span K (P : Set V) = Pi) (c : Ideal R) (h1 : StarSt K (⊤ : Ideal R)) (hc : StarSt K c)
    (n : ℕ) (t : R) (ht : algebraMap R K t + star (algebraMap R K t) = 1)
    (hA : A ≤ P) (hM : M ≤ P) (hdec : ∀ x ∈ P, ∃ a ∈ A, ∃ m ∈ M, x = a + m)
    (hAe : ∀ x ∈ A, ∀ b, H.B x (e b) = 0) (hMf : ∀ y ∈ M, y ∈ Submodule.span K (Set.range f))
    (heP : ∀ b, e b ∈ Pi) (hAΛ : ∀ x ∈ A, x ∈ Bd (c ^ n) Λ)
    (hint : ∀ x ∈ Λ, ∀ y ∈ Λ, H.B x y ∈ (1 : Submodule R K))
    (hk1 : c • dual H P ≤ P) (hk2 : c • P ≤ dual H P) (Φ : V →ₗ[K] V)
    (hΦ1 : ∀ y ∈ M, Φ y ∈ Pi) (hΦ2 : ∀ y ∈ M, ∀ b, H.B (Φ y - y) (e b) = 0)
    (hΦ3 : ∀ y ∈ M, Φ y ∈ Bd (c ^ 4) Λ) :
    ∃ s : V ≃ₗ[K] V, (∀ x y, H.B (s x) (s y) = H.B x y) ∧ (∀ v, v - s v ∈ Submodule.span K (Set.range e)) ∧
      (∀ v, (∀ b, H.B v (e b) = 0) → s v = v) ∧
      (∀ x ∈ P, x ∈ Bd (c ^ (3 * n + 12)) (s • Λ)) ∧
      ∀ x ∈ s • Λ, x ∈ Pi → x ∈ Bd (c ^ (3 * n + 13)) P := by
  obtain ⟨s, hs1, hs2, hs3, hs4⟩ := exists_skew H e f hee Φ (algebraMap R K t)
  set p := pr H e f with hp
  set q := pr H f e with hq
  have hsI : ∀ v, (∀ b, H.B v (e b) = 0) → s v = v := fun v hv => hs3 v (pr_zero H e f hv)
  have hPP : ∀ x ∈ P, ∀ y ∈ P, H.B x y ∈ Bd (c ^ 1) (1 : Submodule R K) := by
    intro x hx y hy a ha
    rw [pow_one] at ha
    rw [← B_smul]
    exact ((mem_dual_iff H P _).1 (smul_le_iff.1 hk2 x hx a ha)).2 y hy
  have hLL : ∀ x ∈ Λ, ∀ y ∈ Λ, H.B x y ∈ Bd (c ^ 0) (1 : Submodule R K) := fun x hx y hy =>
    bd_self (hint x hx y hy)
  have hPPi : ∀ x ∈ P, x ∈ Pi := fun x hx => hPi ▸ Submodule.subset_span hx
  have hePi : Submodule.span K (Set.range e) ≤ Pi := by
    rw [Submodule.span_le]; rintro _ ⟨b, rfl⟩; exact heP b
  have hpM : ∀ y ∈ M, p y = y := fun y hy => pr_fix H hef (hMf y hy)
  have hpA : ∀ x ∈ A, p x = 0 := fun x hx => pr_zero H e f (hAe x hx)
  have hpw : ∀ y ∈ M, p (Φ y - y) = 0 := fun y hy => pr_zero H e f (hΦ2 y hy)
  have hpe : ∀ v ∈ Submodule.span K (Set.range e), p v = 0 := fun v hv =>
    pr_zero H e f fun b => span_perp H (fun a => hee a b) hv
  have hqB : ∀ v w, H.B (q v) w = H.B v (p w) := pr_adj H e f
  have hMM : ∀ y ∈ M, ∀ x ∈ M, H.B y x = 0 := fun y hy x hx =>
    span_perp H (fun b => by rw [← H.herm, span_perp H (fun a => hff a b) (hMf x hx), star_zero]) (hMf y hy)
  have hwA : ∀ y ∈ M, ∀ x ∈ A, H.B (Φ y - y) x ∈ Bd (c ^ (n + 4)) (1 : Submodule R K) := by
    intro y hy x hx
    rw [map_sub, LinearMap.sub_apply]
    exact Submodule.sub_mem _ (bd_mono (pair_both H h1 hc (hΦ3 y hy) (hAΛ x hx) hLL) (by omega))
      (bd_mono (hPP y (hM hy) x (hA hx)) (by omega))
  have hwPi : ∀ y ∈ M, Φ y - y ∈ Pi := fun y hy => Pi.sub_mem (hΦ1 y hy) (hPPi y (hM hy))
  have hu : ∀ y ∈ M, (Φ y - y) - q (Φ y - y) ∈ Bd (c ^ (n + 4 + 1)) P := by
    intro y hy
    refine of_dual H hk1 (hPi ▸ Pi.sub_mem (hwPi y hy) (hePi (pr_mem H _ _ _))) fun x hx => ?_
    obtain ⟨a, ha, m, hm, rfl⟩ := hdec x hx
    rw [map_sub, LinearMap.sub_apply, hqB, map_add p, hpA a ha, hpM m hm, zero_add, map_add, add_sub_cancel_right]
    exact hwA y hy a ha
  have hww : ∀ y ∈ M, ∀ x ∈ M, H.B (Φ y - y) (Φ x - x) ∈ Bd (c ^ (2 * n + 11)) (1 : Submodule R K) := by
    intro y hy x hx
    have h := pair_both H h1 hc (hu y hy) (hu x hx) hPP
    have e1 : H.B (q (Φ y - y)) (Φ x - x - q (Φ x - x)) = 0 := by
      rw [hqB, map_sub p, hpw x hx, hpe _ (pr_mem H _ _ _)]; simp
    have e2 : H.B (Φ y - y) (q (Φ x - x)) = 0 := by
      rw [← H.herm, hqB, hpw y hy]; simp
    rw [map_sub H.B, LinearMap.sub_apply, e1, sub_zero, map_sub (H.B _), e2, sub_zero] at h
    exact bd_mono h (by omega)
  have hz : ∀ y ∈ M, s (Φ y) - y ∈ Bd (c ^ (2 * n + 11 + 1)) P := by
    intro y hy
    have hpy : p (Φ y) = y := by
      have := hpw y hy
      rwa [map_sub, hpM y hy, sub_eq_zero] at this
    have hz0 : s (Φ y) - y = (Φ y - y) - (Φ y - s (Φ y)) := by abel
    rw [hz0]
    refine of_dual H hk1 (hPi ▸ Pi.sub_mem (hwPi y hy) (hePi (hs2 _))) fun x hx => ?_
    obtain ⟨a, ha, m, hm, rfl⟩ := hdec x hx
    rw [map_sub, LinearMap.sub_apply, hs4, map_add p, hpA a ha, hpM m hm, zero_add, map_add, hpy]
    have e1 : H.B (Φ y - y) a + H.B (Φ y - y) m -
        (star (algebraMap R K t) * H.B (Φ y) m - algebraMap R K t * H.B y (Φ m)) =
        H.B (Φ y - y) a + t • (H.B (Φ y) (Φ m) - H.B (Φ y - y) (Φ m - m)) := by
      have : star (algebraMap R K t) = 1 - algebraMap R K t := by rw [← ht]; ring
      rw [this, Algebra.smul_def]
      simp only [map_sub, LinearMap.sub_apply, hMM y hy m hm]
      ring
    rw [e1]
    exact Submodule.add_mem _ (bd_mono (hwA y hy a ha) (by omega)) (Submodule.smul_mem _ _
      (Submodule.sub_mem _ (bd_mono (pair_both H h1 hc (hΦ3 y hy) (hΦ3 m hm) hLL) (by omega)) (hww y hy m hm)))
  have hmem : ∀ x, x ∈ s • Λ ↔ ∃ l ∈ Λ, s l = x := fun x => Submodule.mem_smul_pointwise_iff_exists _ _ _
  have hsR : ∀ (a : R) v, s (a • v) = a • s v := fun a v => by
    rw [← algebraMap_smul K a v, map_smul, algebraMap_smul]
  have hAs : ∀ x ∈ A, x ∈ Bd (c ^ n) (s • Λ) := by
    intro x hx a ha
    exact (hmem _).2 ⟨_, hAΛ x hx a ha, hs3 _ (hpA _ (A.smul_mem a hx))⟩
  have hMs : ∀ y ∈ M, y ∈ Bd (c ^ (3 * n + 12)) (s • Λ) := by
    intro y hy
    have e1 : y = s (Φ y) - (s (Φ y) - y) := by abel
    rw [e1]
    refine Submodule.sub_mem _ (bd_mono (n := 4) ?_ (by omega)) (bd_mono (n := 2 * n + 11 + 1 + n) ?_ (by omega))
    · intro a ha
      exact (hmem _).2 ⟨_, hΦ3 y hy a ha, hsR _ _⟩
    · refine bd_add fun a ha => hAs _ ?_
      obtain ⟨x, hx, m, hm, h⟩ := hdec _ (hz y hy a ha)
      have hz0 : s (Φ y) - y = (Φ y - y) - (Φ y - s (Φ y)) := by abel
      have h2 : p (x + m) = 0 := by
        rw [← h, ← algebraMap_smul K a, map_smul, hz0, map_sub p, hpw y hy, hpe _ (hs2 _)]; simp
      rw [map_add, hpA x hx, hpM m hm, zero_add] at h2
      rw [h, h2, add_zero]; exact hx
  have hP : ∀ x ∈ P, x ∈ Bd (c ^ (3 * n + 12)) (s • Λ) := by
    intro x hx
    obtain ⟨a, ha, m, hm, rfl⟩ := hdec x hx
    exact Submodule.add_mem _ (bd_mono (hAs a ha) (by omega)) (hMs m hm)
  refine ⟨s, hs1, hs2, hsI, hP, fun x hx hxP => ?_⟩
  refine of_dual H hk1 (n := 3 * n + 12) (hPi ▸ hxP) fun y hy => ?_
  refine bd_mono (pair_both H h1 hc (n := 0) (k := 0) (bd_self hx) (hP y hy) ?_) (by omega)
  intro u hu v hv
  obtain ⟨u', hu', rfl⟩ := (hmem u).1 hu
  obtain ⟨v', hv', rfl⟩ := (hmem v).1 hv
  rw [hs1]
  exact hLL _ hu' _ hv'
end GlobalTheory.DegCnt.DualPos
