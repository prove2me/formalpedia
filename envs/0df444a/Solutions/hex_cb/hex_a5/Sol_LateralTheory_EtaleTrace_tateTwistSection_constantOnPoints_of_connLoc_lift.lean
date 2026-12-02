-- Prove2me | solution 1 for LateralTheory.EtaleTrace.tateTwistSection_constantOnPoints_of_connLoc_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T11:27:57.343639+00:00
-- url     : https://prove2.me/submissions/e62c8410-bef8-477d-a08e-553e9c75c4cf

import Definitions.hex_40.hex_56.Def_Development_EtaleCohomology_EtaleTrace_EtaleTateTwistSectionConstantOnPointsOfConnected
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Definitions.hex_7f.hex_0f.Def_Development_EtaleCohomology_EtaleTrace_TateTwistSectionConstantOnPointsOfTwLocPtCov
import Theorems.hex_cd.hex_48.Thm_P2M_LateralTheory_EtaleTrace_res_id__b412a68ea056
import Theorems.hex_bd.hex_f8.Thm_P2M_LateralTheory_EtaleTrace_res_sub__be31f1b2bed9
import Theorems.hex_de.hex_a2.Thm_LateralTheory_EtaleTrace_primK
import Theorems.hex_b0.hex_d7.Thm_LateralTheory_EtaleTrace_q_nsmul
import Theorems.hex_e5.hex_d1.Thm_LateralTheory_EtaleTrace_res_comp
import Theorems.hex_2a.hex_bb.Thm_LateralTheory_EtaleTrace_res_nsmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleTrace
namespace LateralTheory.EtaleTrace
theorem _root_.solution (hT : LateralTheory.EtaleFoundations.CongruenceLocalDecomposition.TwLoc) (hL : ConnLoc) (hP : PtLift) : EtaleTateTwistSectionConstantOnPointsOfConnectedProper := by
  intro l _ k _ _ hl j X p hp s hX y y'
  haveI : NeZero (l ^ j) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have hq : ((l ^ j : ℕ) : k) ≠ 0 := by push_cast; exact pow_ne_zero _ hl
  obtain ⟨ζ0⟩ := primK k (l ^ j) hq
  let φ : k →+* Γ(X, ⊤) := (p.appTop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  let v0 := Sec.res y.1 s
  let t := s - Sec.res p v0
  have key : ∀ z : Pt p, Sec.res z.1 t = Sec.res z.1 s - v0 := by
    intro z
    show Sec.res z.1 (s - Sec.res p v0) = _
    rw [res_sub', ← res_comp, z.2, res_id']
  have hne : Nonempty (S k) := inferInstance
  let P : ∀ V : Scheme.{0}, (V ⟶ X) → Prop := fun V g => ∀ (W : Scheme.{0}) (h : W ⟶ V), Nonempty W → Sec.res (h ≫ g) t = 0
  let Q : ∀ V : Scheme.{0}, (V ⟶ X) → Prop := fun V g => ∀ (W : Scheme.{0}) (h : W ⟶ V), Nonempty W → Sec.res (h ≫ g) t ≠ 0
  have hPs : ∀ (V W : Scheme.{0}) (g : V ⟶ X) (h : W ⟶ V), P V g → P W (h ≫ g) := by
    intro V W g h hg W' h' hW'
    rw [← Category.assoc]; exact hg W' (h' ≫ h) hW'
  have hQs : ∀ (V W : Scheme.{0}) (g : V ⟶ X) (h : W ⟶ V), Q V g → Q W (h ≫ g) := by
    intro V W g h hg W' h' hW'
    rw [← Category.assoc]; exact hg W' (h' ≫ h) hW'
  have hE : ∀ (V : Scheme.{0}) (g : V ⟶ X), IsEmpty V → P V g ∧ Q V g := by
    intro V g hV
    exact ⟨fun W h hW => (hV.false (h.base (Classical.choice hW))).elim,
      fun W h hW => (hV.false (h.base (Classical.choice hW))).elim⟩
  have hD : ∀ (V : Scheme.{0}) (g : V ⟶ X), P V g → Q V g → IsEmpty V := by
    intro V g hPg hQg
    by_contra hV
    rw [not_isEmpty_iff] at hV
    exact hQg V (𝟙 V) hV (hPg V (𝟙 V) hV)
  have hPQ : Loc X (fun V g => P V g ∨ Q V g) := by
    obtain ⟨Sv, hSv, hSs⟩ := (hT (l ^ j) 0).1 X (ζ0.map φ) t
    refine ⟨Sv, hSv, fun V g hg => ?_⟩
    obtain ⟨c, hc⟩ := hSs V g hg
    by_cases hqc : l ^ j ∣ c
    · left
      intro W h _
      rw [res_comp, hc, res_nsmul]
      obtain ⟨m, rfl⟩ := hqc
      rw [mul_comm]
      first
        | (rw [mul_nsmul, q_nsmul, nsmul_zero])
        | (rw [mul_nsmul', q_nsmul, nsmul_zero])
        | (rw [mul_nsmul', q_nsmul, smul_zero])
        | (rw [mul_nsmul, q_nsmul, smul_zero])
    · right
      intro W h hW hz
      haveI := hW
      apply hqc
      rw [res_comp, hc, res_nsmul, (hT (l ^ j) 0).2.2] at hz
      exact (hT (l ^ j) 0).2.1 W _ c hz
  have hy0 : Sec.res y.1 t = 0 := by rw [key]; exact sub_self _
  rcases hL hX P Q hPs hQs hE hD hPQ with hLP | hLQ
  · obtain ⟨V, g, w, hg, hw⟩ := hP k y'.1 P hLP
    have h1 := hg (S k) w hne
    rw [hw, key, sub_eq_zero] at h1
    exact h1.symm
  · obtain ⟨V, g, w, hg, hw⟩ := hP k y.1 Q hLQ
    exact absurd (by rw [hw]; exact hy0) (hg (S k) w hne)
end LateralTheory.EtaleTrace
