-- Prove2me | solution 1 for GlobalTheory.PlaneSplit.diag_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:54:04.157862+00:00
-- url     : https://prove2.me/submissions/0f21b7a2-8e1d-4bed-8e5d-41143f8a4b7e

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_71.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteUnimodularPlaneSplitAlongVector
import Theorems.hex_10.hex_da.Thm_GlobalTheory_PlaneSplit_span_eq_colon
import Theorems.hex_48.hex_c8.Thm_GlobalTheory_PlaneSplit_dual_ne_bot
import Theorems.hex_9c.hex_00.Thm_GlobalTheory_PlaneSplit_eq_span_fixed
import Theorems.hex_d2.hex_ce.Thm_GlobalTheory_PlaneSplit_isLattice_of
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.PlaneSplit
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace GlobalTheory.PlaneSplit
theorem _root_.solution (β₁ β₂ : E) (h1 : star β₁ = β₁) (h2 : star β₂ = β₂) (h10 : β₁ ≠ 0) (h20 : β₂ ≠ 0)
    (L : Submodule (𝓞 E) (E × E)) (hfg : L.FG) (hp : ∃ x ∈ L, x.1 ≠ 0) (hq : ∃ x ∈ L, x.2 ≠ 0)
    (hL : ∀ x, x ∈ L ↔ ∀ y ∈ L, IsIntegral ℤ (star y.1 * β₁ * x.1 + star y.2 * β₂ * x.2)) :
    ∃ (A B : Submodule (𝓞 E) E) (𝔫 : Ideal (𝓞 E)), Submodule.IsLattice E A ∧ Submodule.IsLattice E B ∧
      (∀ t, t ∈ A ↔ (t, 0) ∈ L) ∧ (∀ t, t ∈ B ↔ (0, t) ∈ L) ∧
      Submodule.span (𝓞 E) {t | ∃ x ∈ A, ∃ y ∈ A, t = star x * β₁ * y} =
        Submodule.map (Algebra.linearMap (𝓞 E) E) 𝔫 ∧
      Submodule.span (𝓞 E) {t | ∃ x ∈ B, ∃ y ∈ B, t = star x * β₂ * y} =
        Submodule.map (Algebra.linearMap (𝓞 E) E) 𝔫 ∧
      𝔫 = Ideal.span {t | t ∈ 𝔫 ∧ star (t : E) = t} := by
  let A := L.comap (LinearMap.inl (𝓞 E) E E)
  let B := L.comap (LinearMap.inr (𝓞 E) E E)
  let P := L.map (LinearMap.fst (𝓞 E) E E)
  let Q := L.map (LinearMap.snd (𝓞 E) E E)
  have hA : ∀ t, t ∈ A ↔ (t, 0) ∈ L := fun t => Iff.rfl
  have hB : ∀ t, t ∈ B ↔ (0, t) ∈ L := fun t => Iff.rfl
  have hPfg : P.FG := hfg.map _
  have hQfg : Q.FG := hfg.map _
  have hPne : P ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := hp
    exact fun h => hx0 ((Submodule.eq_bot_iff _).1 h _ ⟨x, hx, rfl⟩)
  have hQne : Q ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := hq
    exact fun h => hx0 ((Submodule.eq_bot_iff _).1 h _ ⟨x, hx, rfl⟩)
  have hAP : ∀ t, t ∈ A ↔ ∀ a ∈ P, IsIntegral ℤ (star a * β₁ * t) := by
    intro t
    rw [hA, hL]
    constructor
    · rintro h _ ⟨y, hy, rfl⟩
      simpa using h y hy
    · intro h y hy
      simpa using h y.1 ⟨y, hy, rfl⟩
  have hBQ : ∀ t, t ∈ B ↔ ∀ a ∈ Q, IsIntegral ℤ (star a * β₂ * t) := by
    intro t
    rw [hB, hL]
    constructor
    · rintro h _ ⟨y, hy, rfl⟩
      simpa using h y hy
    · intro h y hy
      simpa using h y.2 ⟨y, hy, rfl⟩
  have hAle : A ≤ P := fun t ht => ⟨(t, 0), ht, rfl⟩
  have hBle : B ≤ Q := fun t ht => ⟨(0, t), ht, rfl⟩
  set S := Submodule.span (𝓞 E) {t | ∃ x ∈ A, ∃ y ∈ A, t = star x * β₁ * y} with hS
  set T := Submodule.span (𝓞 E) {t | ∃ x ∈ B, ∃ y ∈ B, t = star x * β₂ * y} with hT
  have hS1 : S ≤ LinearMap.range (Algebra.linearMap (𝓞 E) E) := by
    rw [hS, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨⟨_, (hAP y).1 hy x (hAle hx)⟩, rfl⟩
  have hT1 : T ≤ LinearMap.range (Algebra.linearMap (𝓞 E) E) := by
    rw [hT, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨⟨_, (hBQ y).1 hy x (hBle hx)⟩, rfl⟩
  have hSc := span_eq_colon P A β₁ h1 h10 hPfg hPne hAP
  have hTc := span_eq_colon Q B β₂ h2 h20 hQfg hQne hBQ
  have hST : S = T := by
    apply le_antisymm
    · intro c hc
      obtain ⟨r, rfl⟩ := hS1 hc
      rw [hTc]
      rintro _ ⟨y, hy, rfl⟩
      have e1 := (hA _).1 ((hSc _).1 hc y.1 ⟨y, hy, rfl⟩)
      have e2 := L.sub_mem (L.smul_mem r hy) e1
      rw [hB]
      convert e2 using 1
      ext <;> simp [Algebra.smul_def]
    · intro c hc
      obtain ⟨r, rfl⟩ := hT1 hc
      rw [hSc]
      rintro _ ⟨y, hy, rfl⟩
      have e1 := (hB _).1 ((hTc _).1 hc y.2 ⟨y, hy, rfl⟩)
      have e2 := L.sub_mem (L.smul_mem r hy) e1
      rw [hA]
      convert e2 using 1
      ext <;> simp [Algebra.smul_def]
  have hmap : S = Submodule.map (Algebra.linearMap (𝓞 E) E) (S.comap (Algebra.linearMap (𝓞 E) E)) :=
    (Submodule.map_comap_eq_self hS1).symm
  refine ⟨A, B, S.comap (Algebra.linearMap (𝓞 E) E),
    isLattice_of A (hPfg.of_le hAle) (dual_ne_bot P A β₁ h1 h10 hPfg hPne hAP),
    isLattice_of B (hQfg.of_le hBle) (dual_ne_bot Q B β₂ h2 h20 hQfg hQne hBQ), hA, hB, hmap,
    hST ▸ hmap, eq_span_fixed P A β₁ h1 h10 hPfg hPne hAP _ hmap⟩
end GlobalTheory.PlaneSplit
