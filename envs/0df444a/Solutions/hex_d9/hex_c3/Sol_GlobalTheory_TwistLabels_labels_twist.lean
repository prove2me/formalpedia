-- Prove2me | solution 1 for GlobalTheory.TwistLabels.labels_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:23:18.34531+00:00
-- url     : https://prove2.me/submissions/70c6ec48-d6da-4209-a3d6-d6e7bb48bf06

import Mathlib
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsStrict
import Definitions.hex_95.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionLabelSystemTwistByCompatibleRoots
import Theorems.hex_36.hex_f8.Thm_GlobalTheory_TwistLabels_wp_eq
import Theorems.hex_37.hex_e3.Thm_GlobalTheory_TwistLabels_rel_mul
import Theorems.hex_ba.hex_4a.Thm_GlobalTheory_TwistLabels_qEq_iff
import Theorems.hex_e6.hex_93.Thm_GlobalTheory_TwistLabels_pow_s_eq
import Theorems.hex_1e.hex_1d.Thm_GlobalTheory_TwistLabels_zpow_pow_comm
import Theorems.hex_47.hex_a6.Thm_GlobalTheory_TwistLabels_rel_surj
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_57.hex_bb.Thm_GlobalTheory_Ex_NumD_qEq_iff
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_be.hex_f9.Thm_GlobalTheory_TauTwist_IsScalarForm_pow
import Theorems.hex_ad.hex_bc.Thm_ReciprocityTheory_ChartRestriction_G_Chart_rel_mul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory.ModelData
open GlobalTheory GlobalTheory.TwistLabels
namespace GlobalTheory.TwistLabels
theorem _root_.solution : ∀ (C : Type) [Field C] (N : NumD C) (La : Type) [AddCommGroup La] (EF : LinearMap.BilinForm ℤ La) (ζ : ℕ → Cˣ) (lab : ∀ k : ℕ, La → N.QT k) (k₀ : ℕ) (β : N.Form k₀) (u : Cˣ) (r : ℕ → Cˣ), Roots u r → Labels N EF ζ lab → ∀ p : ∀ k : ℕ, La → (N.twist β u).QT k, (∀ k, 0 < k → ∀ x, TwRel β u (r k) (lab k x) (p k x)) → Labels (N.twist β u) EF ζ p := by
  intro C _ N La _ EF ζ lab k₀ β u r hr ⟨h1, h2, h3, h4, h5⟩ p hp
  refine ⟨fun k hk a b => ?_, fun k hk a b => ?_, fun k hk q' => ?_, fun k m hk hm a q' e1 e2 => ?_, fun k hk a b => ?_⟩
  · exact (qEq_iff (hr.pow hk) (rel_mul (hp k hk a) (hp k hk b)) (hp k hk (a + b))).2 (h1 k hk a b)
  · exact (qEq_iff (hr.pow hk) (hp k hk a) (hp k hk b)).trans (h2 k hk a b)
  · obtain ⟨q, hq⟩ := rel_surj (hr.pow hk) q'
    obtain ⟨a, ha⟩ := h3 k hk q
    exact ⟨a, (qEq_iff (hr.pow hk) (hp k hk a) hq).2 ha⟩
  · obtain ⟨q, hq⟩ := rel_surj (hr.pow hk) q'
    have t := hp (k * m) (Nat.mul_pos hk hm) a
    have e : q.1.1 = (lab (k * m) a).1.1 := hq.1.symm.trans (e1.trans t.1)
    refine (qEq_iff (hr.pow hk) hq (hp k hk a)).2 (h4 k m hk hm a q e (NumD.Gt.ext ?_ (funext fun z => ?_)))
    · rw [← hq.2.1, e2, NumD.Gt.pow_b, NumD.Gt.pow_b, t.2.1]; rfl
    · have s := pow_s_eq _ _ t.2.1 z _ (t.2.2 z) m
      rw [← e2, hq.2.2, e, zpow_pow_comm, hr.2 k m hk hm] at s
      exact mul_right_cancel s
  · exact (wp_eq (hp k hk a) (hp k hk b)).trans (h5 k hk a b)
end GlobalTheory.TwistLabels
