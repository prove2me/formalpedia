-- Prove2me | solution 1 for GlobalTheory.Cyc.DictKs.dense_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:05:06.874919+00:00
-- url     : https://prove2.me/submissions/568865cb-54c3-4b2c-92bc-2d78e861d7f3

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_cd.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocLatV
import Theorems.hex_5e.hex_57.Thm_GlobalTheory_Cyc_DictKs_le_v_iff
import Theorems.hex_41.hex_ae.Thm_GlobalTheory_Cyc_DictKs_norm_eq_of_v
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d5.hex_01.Thm_GlobalTheory_Cyc_cyc_basic
import Theorems.hex_8a.hex_fd.Thm_GlobalTheory_Cyc_gen_dense


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.DictKs
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc.DictKs
theorem _root_.solution (P : LocPrime l) (AI : LocAinf l P) (K : FinExt l) (s : ℕ) (LL : FinExt l)
    (h : Good K s LL)
    (W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) (Module.finrank ℚ_[l] ↥(K0 K))) (hs : W.s = s)
    (M : Submonoid ↥W.GKs) (hM : IsClosed (M : Set ↥W.GKs))
    (h1 : ∀ g : ↥W.GKs, W.resΓ (g : ↥(GK K)) = 1 → g ∈ M)
    (h2 : ∀ g : ↥W.GKs, W.resΓ (g : ↥(GK K)) = W.gam → g ∈ M) (g : ↥W.GKs) : g ∈ M := by
  have hχ : IsCyc P.χQ := P.χQ_cyc
  have hact : IsActC AI.actC := ⟨AI.actC_ext, AI.actC_norm⟩
  have hcb := (cyc_basic l P.χQ hχ).2.2 K
  have hK0 : ∀ x : ↥(GK K), (x : GQ l) ∈ (K0 K).fixingSubgroup := fun x =>
    IntermediateField.fixingSubgroup_antitone (inf_le_left : K0 K ≤ K.1) x.2
  have hmem : ∀ x : ↥(GK K), x ∈ W.GKs ↔ (x : GQ l) ∈ Gj K s := by
    intro x
    rw [W.GKs_def, (hcb x (hK0 x)).1 s, hs, P.PD_χ, ← le_v_iff P LL,
      (algebraMap ℚ_[l] ↥LL.1).map_sub, (algebraMap ℚ_[l] ↥LL.1).map_one]
  have hGj : Gj K s ≤ GK K := IntermediateField.fixingSubgroup_antitone h.2.2.1
  obtain ⟨γ, hγ⟩ := W.resΓ_onto W.gam
  have hγv : ‖(P.χQ (γ : GQ l) : ℚ_[l]) - 1‖ = (l : ℝ) ^ (-(s : ℤ)) := by
    apply norm_eq_of_v P LL
    have := W.gam_gen
    rw [← hγ, W.χΓ_res, hs, P.PD_χ] at this
    rw [map_sub, map_one]
    exact this
  have hγj : (γ : GQ l) ∈ Gj K s := ((hcb γ (hK0 γ)).1 s).2 hγv.le
  have hd := ((gen_dense l AI.actC P.χQ hact hχ K s ⟨h.1, h.2.1⟩).2 γ ⟨hγj, hγv⟩).2.2
    ((hmem g).1 g.2)
  let j : ↥W.GKs → GQ l := fun x => ((x : ↥(GK K)) : GQ l)
  have hj : Topology.IsInducing j := Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  have hsub : {x | ∃ h ∈ Hinf K, ∃ a : ℕ, x = h * (γ : GQ l) ^ a} ⊆ j '' (M : Set ↥W.GKs) := by
    rintro _ ⟨η, hη, a, rfl⟩
    have hη0 : η ∈ (K0 K).fixingSubgroup :=
      IntermediateField.fixingSubgroup_antitone (le_sup_left : K0 K ≤ Kinf K) hη
    have hη1 : P.χQ η = 1 := (hcb η hη0).2.1 hη
    have hηj : η ∈ Gj K s := ((hcb η hη0).1 s).2 (by
      rw [hη1, Units.val_one, sub_self, norm_zero]
      positivity)
    let η' : ↥W.GKs := ⟨⟨η, hGj hηj⟩, (hmem _).2 hηj⟩
    let γ' : ↥W.GKs := ⟨γ, (hmem _).2 hγj⟩
    refine ⟨η' * γ' ^ a, M.mul_mem (h1 η' ?_) (M.pow_mem (h2 γ' hγ) a), rfl⟩
    apply W.χΓ_inj
    rw [map_one]
    apply Units.ext
    apply Subtype.ext
    have := W.χΓ_res η'
    rw [P.PD_χ] at this
    change _ = algebraMap ℚ_[l] ↥LL.1 (P.χQ η : ℚ_[l]) at this
    rw [hη1, Units.val_one, map_one] at this
    exact this
  have := closure_mono hsub hd
  have h3 : g ∈ closure (M : Set ↥W.GKs) := by
    rw [hj.closure_eq_preimage_closure_image]
    exact this
  rwa [hM.closure_eq] at h3
end GlobalTheory.Cyc.DictKs
