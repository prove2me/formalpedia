-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.kfin_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:26:45.17018+00:00
-- url     : https://prove2.me/submissions/4638aa92-ed59-41af-af14-fc979a39ce69

import Definitions.hex_4a.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ExistsKhwGenSubOfKType
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_c4.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsKfin
import Theorems.hex_81.hex_59.Thm_ReciprocityTheory_ChartRestriction_DS_kfin_mapsTo_orth
import Theorems.hex_4a.hex_44.Thm_ReciprocityTheory_ChartRestriction_DS_kfin_starProj_comm
import Theorems.hex_f8.hex_15.Thm_ReciprocityTheory_ChartRestriction_DS_closure_inUJ_of_mem_Kset
import Theorems.hex_be.hex_01.Thm_ReciprocityTheory_ChartRestriction_DS_exists_khw
import Theorems.hex_fd.hex_04.Thm_ReciprocityTheory_ChartRestriction_DS_exists_layer_of_mem_genSub
import Theorems.hex_35.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_finiteDimensional_layer
import Theorems.hex_2b.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_isInfUnitary_of_isDerivedOn
import Theorems.hex_78.hex_d8.Thm_ReciprocityTheory_ChartRestriction_DS_isKStableSub_of_kStable
import Theorems.hex_1d.hex_c1.Thm_ReciprocityTheory_ChartRestriction_DS_isKUnitary_of_isInfUnitary
import Theorems.hex_c9.hex_05.Thm_ReciprocityTheory_ChartRestriction_DS_isWtOn_iff
import Theorems.hex_b7.hex_c5.Thm_ReciprocityTheory_ChartRestriction_DS_kStable_of_isKStableSub
import Theorems.hex_c5.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_layer_kStable
import Theorems.hex_ae.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_layer_le_genSub
import Theorems.hex_b4.hex_23.Thm_ReciprocityTheory_ChartRestriction_DS_layer_mono
import Theorems.hex_77.hex_a2.Thm_ReciprocityTheory_ChartRestriction_DS_mir_Kset_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
  {E : Fin n → Fin n → Module.End ℂ D} {V : Submodule ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E)
    (hVf : FiniteDimensional ℂ V) (hVk : IsKStableSub ε E V)
    (S : Submodule ℂ H) (hS : S ≤ closGen E V) [FiniteDimensional ℂ S]
    (hSK : ∀ k ∈ Kset ε, ∀ x ∈ S, σ k x ∈ S) (m : ℕ)
    (hm : ∀ (μ : Fin n → ℝ) (w : D), w ∈ genSub E V → IsKHWVec ε E μ w →
      (∃ s ∈ S, s ≠ 0 ∧ Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) σ μ s) → w ∈ layer ε E V m) :
    S ≤ (layer ε E V m).map D.subtype := by
  classical
  have hE := hD.glRep
  have hU : IsInfUnitary ε E := isInfUnitary_of_isDerivedOn hσ hD
  have hUK : IsKUnitary ε E := isKUnitary_of_isInfUnitary hU
  haveI : CompleteSpace S := FiniteDimensional.complete ℂ S
  set Lm : Submodule ℂ D := layer ε E V m with hLm
  have hLmf : FiniteDimensional ℂ Lm := finiteDimensional_layer hVf m
  haveI : CompleteSpace Lm := FiniteDimensional.complete ℂ Lm
  set Fm : Submodule ℂ H := Lm.map D.subtype with hFm
  have hFmf : FiniteDimensional ℂ Fm := Module.Finite.map Lm D.subtype
  haveI : CompleteSpace Fm := FiniteDimensional.complete ℂ Fm
  intro x hx
  by_contra hxF
  obtain ⟨y, hy⟩ : ∃ y, y = x - Fm.starProjection x := ⟨_, rfl⟩
  have hy0 : y ≠ 0 := by
    intro h
    apply hxF
    rw [← Submodule.starProjection_eq_self_iff]
    rw [hy] at h
    exact (sub_eq_zero.1 h).symm
  have hyF : y ∈ Fmᗮ := hy ▸ Fm.sub_starProjection_mem_orthogonal x
  have hFcl : Fm ≤ closGen E V :=
    (Submodule.map_mono (layer_le_genSub m)).trans (Submodule.le_topologicalClosure _)
  have hycl : y ∈ ((genSub E V).map D.subtype).topologicalClosure := by
    rw [hy]
    exact Submodule.sub_mem _ (hS hx) (hFcl (Fm.starProjection_apply_mem x))
  obtain ⟨z0, hz0M, hz0⟩ : ∃ z0 : D, z0 ∈ genSub E V ∧ inner ℂ (z0 : H) y ≠ 0 := by
    by_contra hno
    push_neg at hno
    have hyo : y ∈ ((genSub E V).map D.subtype)ᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro u ⟨z1, hz1, rfl⟩
      exact hno z1 hz1
    rw [← Submodule.orthogonal_closure] at hyo
    have := (Submodule.inf_orthogonal_eq_bot _).le ⟨hycl, hyo⟩
    exact hy0 ((Submodule.mem_bot ℂ).1 this)
  obtain ⟨l0, hl0⟩ := exists_layer_of_mem_genSub hE hVk hz0M
  have hLlf : FiniteDimensional ℂ (layer ε E V (max l0 m)) := finiteDimensional_layer hVf _
  obtain ⟨GD, hGD⟩ : ∃ GD : Submodule ℂ D, GD = layer ε E V (max l0 m) ⊓ Lmᗮ := ⟨_, rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z' : D, z' = z0 - Lm.starProjection z0 := ⟨_, rfl⟩
  have hz'GD : z' ∈ GD := by
    rw [hGD, hz']
    exact ⟨Submodule.sub_mem _ (layer_mono (le_max_left l0 m) hl0)
      (layer_mono (le_max_right l0 m) (Lm.starProjection_apply_mem z0)),
      Lm.sub_starProjection_mem_orthogonal z0⟩
  have hz'Lm : z' ∈ Lmᗮ := by
    rw [hGD] at hz'GD
    exact hz'GD.2
  have hz'x : inner ℂ (z' : H) x ≠ 0 := by
    have e1 : inner ℂ (z' : H) (Fm.starProjection x) = 0 := by
      obtain ⟨f, hf, hfx⟩ := Submodule.mem_map.1 (Fm.starProjection_apply_mem x)
      rw [← hfx]
      have := (Submodule.mem_orthogonal' _ _).1 hz'Lm f hf
      rw [Submodule.coe_inner] at this
      exact this
    have e2 : inner ℂ ((Lm.starProjection z0 : D) : H) y = 0 :=
      (Submodule.mem_orthogonal _ _).1 hyF _ (Submodule.mem_map_of_mem (Lm.starProjection_apply_mem z0))
    have e3 : inner ℂ (z' : H) x = inner ℂ (z' : H) y + inner ℂ (z' : H) (Fm.starProjection x) := by
      rw [← inner_add_right, hy, sub_add_cancel]
    have e4 : inner ℂ (z' : H) y = inner ℂ (z0 : H) y := by
      rw [hz', Submodule.coe_sub, inner_sub_left, e2, sub_zero]
    rw [e3, e1, add_zero, e4]
    exact hz0
  have hLmk := layer_kStable hE hVk m
  have hGDk : IsKStableSub ε E GD := by
    rw [hGD]
    intro a b hab v hv
    refine ⟨layer_kStable hE hVk _ a b hab v hv.1, ?_⟩
    refine (Submodule.mem_orthogonal' _ _).2 fun u hu => ?_
    rw [hUK a b hab v u]
    exact (Submodule.mem_orthogonal' _ _).1 hv.2 _ (hLmk b a hab.symm u hu)
  have hGDf : FiniteDimensional ℂ GD := by
    rw [hGD]
    exact Submodule.finiteDimensional_of_le inf_le_left
  have hGDL : GD ≤ layer ε E V (max l0 m) := by rw [hGD]; exact inf_le_left
  have hGDo : GD ≤ Lmᗮ := by rw [hGD]; exact inf_le_right
  have hGDK := kStable_of_isKStableSub hσ hD GD hGDf hGDk
  obtain ⟨G0, hG0⟩ : ∃ G0 : Submodule ℂ D, G0 = GD ⊓ (Sᗮ).comap D.subtype := ⟨_, rfl⟩
  have hG0GD : G0 ≤ GD := by rw [hG0]; exact inf_le_left
  have hG0S : ∀ v ∈ G0, (v : H) ∈ Sᗮ := by
    intro v hv
    rw [hG0] at hv
    exact hv.2
  have hG0mem : ∀ v ∈ GD, (v : H) ∈ Sᗮ → v ∈ G0 := by
    intro v hv hvS
    rw [hG0]
    exact ⟨hv, hvS⟩
  have hG0f : FiniteDimensional ℂ G0 := Submodule.finiteDimensional_of_le hG0GD
  haveI : CompleteSpace G0 := FiniteDimensional.complete ℂ G0
  have hG0K : ∀ k ∈ Kset ε, ∀ v ∈ G0, ∃ w ∈ G0, (w : H) = σ k v := by
    intro k hk v hv
    obtain ⟨w, hw, hwv⟩ := hGDK k hk v (hG0GD hv)
    refine ⟨w, hG0mem w hw ?_, hwv⟩
    rw [hwv]
    exact kfin_mapsTo_orth (σ k) (hσ.2.1 k (closure_inUJ_of_mem_Kset hk)) S (hSK k hk) (hG0S v hv)
  have hG0k : IsKStableSub ε E G0 := isKStableSub_of_kStable hσ hD G0 hG0f hG0K
  obtain ⟨G1, hG1⟩ : ∃ G1 : Submodule ℂ D, G1 = GD ⊓ G0ᗮ := ⟨_, rfl⟩
  have hG1f : FiniteDimensional ℂ G1 := by
    rw [hG1]
    exact Submodule.finiteDimensional_of_le inf_le_left
  have hG1k : IsKStableSub ε E G1 := by
    rw [hG1]
    intro a b hab v hv
    refine ⟨hGDk a b hab v hv.1, ?_⟩
    refine (Submodule.mem_orthogonal' _ _).2 fun u hu => ?_
    rw [hUK a b hab v u]
    exact (Submodule.mem_orthogonal' _ _).1 hv.2 _ (hG0k b a hab.symm u hu)
  have hG1ne : G1 ≠ ⊥ := by
    intro hbot
    have hbb1 : z' - G0.starProjection z' ∈ G1 := by
      rw [hG1]
      exact ⟨Submodule.sub_mem _ hz'GD (hG0GD (G0.starProjection_apply_mem z')),
        G0.sub_starProjection_mem_orthogonal z'⟩
    rw [hbot] at hbb1
    have hbb0 : z' - G0.starProjection z' = 0 := (Submodule.mem_bot ℂ).1 hbb1
    have hz'G0 : z' ∈ G0 := by
      rw [sub_eq_zero.1 hbb0]
      exact G0.starProjection_apply_mem z'
    exact hz'x ((Submodule.mem_orthogonal' _ _).1 (hG0S z' hz'G0) x hx)
  obtain ⟨w, hwG1, hw0, μ, hμ⟩ := exists_khw hE hUK hG1f hG1k hG1ne
  have hwGD : w ∈ GD := by
    rw [hG1] at hwG1
    exact hwG1.1
  have hwG0o : w ∈ G0ᗮ := by
    rw [hG1] at hwG1
    exact hwG1.2
  have hwM : w ∈ genSub E V := layer_le_genSub _ (hGDL hwGD)
  have hwS : ∃ s ∈ S, s ≠ 0 ∧ Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) σ μ s := by
    refine ⟨S.starProjection (w : H), S.starProjection_apply_mem _, ?_, ?_⟩
    · intro h0
      have hwSo : (w : H) ∈ Sᗮ := by
        have := S.sub_starProjection_mem_orthogonal (w : H)
        rwa [h0, sub_zero] at this
      have := (Submodule.mem_orthogonal' _ _).1 hwG0o w (hG0mem w hwGD hwSo)
      exact hw0 ((inner_self_eq_zero (𝕜 := ℂ)).1 this)
    · intro θ hθ
      have hθK : Matrix.diagonal (fun a => Complex.exp ((θ a : ℂ) * Complex.I)) ∈ Kset ε := by
        rw [← mir_Kset_eq]; exact hθ
      have hwt := (isWtOn_iff hσ hD w μ).2 hμ.1
      rw [← kfin_starProj_comm _ (hσ.2.1 _ (closure_inUJ_of_mem_Kset hθK)) S (hSK _ hθK), hwt θ hθ,
        map_smul]
  have hwm := hm μ w hwM hμ hwS
  have := (Submodule.mem_orthogonal' _ _).1 (hGDo hwGD) w hwm
  exact hw0 ((inner_self_eq_zero (𝕜 := ℂ)).1 this)
end ReciprocityTheory.ChartRestriction.DS
