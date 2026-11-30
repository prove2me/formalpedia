-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.coefB_toSum_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T17:14:10.757734+00:00
-- url     : https://prove2.me/submissions/e053b989-3051-4d38-800b-84833cbd1ee0

import Definitions.hex_60.hex_19.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_HidaSetting
import Definitions.hex_bc.hex_27.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TensorV
import Definitions.hex_31.hex_36.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_CasimirKKhwVec
import Definitions.hex_66.hex_e8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_MulMulSubMulMulEqAdd
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_c0.hex_9a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_KUnitB
import Definitions.hex_ae.hex_80.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CoefAInnerEqZero
import Definitions.hex_c6.hex_2e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CoefBTensSubKStable
import Theorems.hex_2c.hex_51.Thm_ReciprocityTheory_ChartRestriction_DS_coefB_adm
import Theorems.hex_88.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_coefTr_apply
import Theorems.hex_85.hex_06.Thm_ReciprocityTheory_ChartRestriction_DS_coefTr_casimirK
import Theorems.hex_ec.hex_63.Thm_ReciprocityTheory_ChartRestriction_DS_coefB_isKUnitary
import Theorems.hex_d8.hex_2c.Thm_ReciprocityTheory_ChartRestriction_DS_coefB_tensSub_kStable
import Theorems.hex_78.hex_ab.Thm_ReciprocityTheory_ChartRestriction_DS_coefB_casimirK_mem
import Theorems.hex_66.hex_e6.Thm_ReciprocityTheory_ChartRestriction_DS_coefB_locFin
import Theorems.hex_dd.hex_5e.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_coefB___casimirK_9818b3c5805b
import Theorems.hex_ab.hex_0b.Thm_ReciprocityTheory_ChartRestriction_DS_casimirK_inner_symm
import Theorems.hex_a7.hex_d5.Thm_ReciprocityTheory_ChartRestriction_DS_closure_E_mem_genSub
import Theorems.hex_26.hex_c3.Thm_ReciprocityTheory_ChartRestriction_DS_coefA_high
import Theorems.hex_1b.hex_d5.Thm_ReciprocityTheory_ChartRestriction_DS_coefA_toSum
import Theorems.hex_fd.hex_04.Thm_ReciprocityTheory_ChartRestriction_DS_exists_layer_of_mem_genSub
import Theorems.hex_35.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_finiteDimensional_layer
import Theorems.hex_2b.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_isInfUnitary_of_isDerivedOn
import Theorems.hex_1d.hex_c1.Thm_ReciprocityTheory_ChartRestriction_DS_isKUnitary_of_isInfUnitary
import Theorems.hex_c5.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_layer_kStable
import Theorems.hex_ae.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_layer_le_genSub
import Theorems.hex_b4.hex_23.Thm_ReciprocityTheory_ChartRestriction_DS_layer_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
  {E : Fin n → Fin n → Module.End ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (dual : Bool) (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E)
    {lam' : Fin n → ℝ} {V V' : Submodule ℂ D} (hVf : FiniteDimensional ℂ V)
    (hVk : IsKStableSub ε E V) (hgap' : StdGap ε lam') (hV' : IsKIrrHW ε E (lowK ε lam') V')
    (hc' : ∀ v ∈ V', casimir E v = (casVal lam' : ℂ) • v) {ι : D →ₗ[ℂ] (Fin n → D)}
    (hι : IsGKEmb dual ε σ E (genSub E V) (genSub E V') ι) :
    ∀ f ∈ tensSub (genSub E V), ∃ z ∈ genSub E V', ∀ y ∈ genSub E V',
      inner ℂ z y = ∑ c, inner ℂ (f c) (ι y c) := by
  intro f hf
  have hE := hD.glRep
  have hU := isInfUnitary_of_isDerivedOn hσ hD
  have hUk := isKUnitary_of_isInfUnitary hU
  have hf' : ∀ c, ∃ m, f c ∈ layer ε E V m := fun c =>
    exists_layer_of_mem_genSub hE hVk ((Submodule.mem_pi.1 hf) c (Set.mem_univ c))
  choose m hm using hf'
  set k := Finset.univ.sup m
  have hk : ∀ c, f c ∈ layer ε E V k := fun c =>
    layer_mono (Finset.le_sup (f := m) (Finset.mem_univ c)) (hm c)
  set e := WithLp.linearEquiv 2 ℂ (Fin n → D)
  set TY := casimirK ε (fun a b => coefTr (tensF dual E a b))
  have hTY : ∀ x y, inner ℂ (TY x) y = inner ℂ x (TY y) :=
    casimirK_inner_symm (coefB_isKUnitary dual hUk)
  have hTYa : ∀ u, TY (WithLp.toLp 2 u) = WithLp.toLp 2 (casimirK ε (tensF dual E) u) := by
    intro u
    simp only [TY, coefTr_casimirK, coefTr_apply]
  set Lk := tensSub (n := n) (layer ε E V k)
  set L : Submodule ℂ (WithLp 2 (Fin n → D)) := Lk.comap e.toLinearMap
  have hLd : FiniteDimensional ℂ L := by
    set P : (Fin n → layer ε E V k) →ₗ[ℂ] WithLp 2 (Fin n → D) :=
      e.symm.toLinearMap ∘ₗ LinearMap.pi (fun c => (layer ε E V k).subtype ∘ₗ LinearMap.proj c)
    have : FiniteDimensional ℂ (layer ε E V k) := finiteDimensional_layer hVf k
    have hle : L ≤ LinearMap.range P := by
      intro u hu
      have hu' : ∀ c, WithLp.ofLp u c ∈ layer ε E V k := fun c =>
        (Submodule.mem_pi.1 hu) c (Set.mem_univ c)
      exact ⟨fun c => ⟨WithLp.ofLp u c, hu' c⟩, rfl⟩
    exact Submodule.finiteDimensional_of_le hle
  have hLs : ∀ x ∈ L, TY x ∈ L := by
    intro x hx
    have : TY x = WithLp.toLp 2 (casimirK ε (tensF dual E) (WithLp.ofLp x)) := hTYa _
    have h2 : casimirK ε (tensF dual E) (WithLp.ofLp x) ∈ Lk :=
      coefB_casimirK_mem (coefB_tensSub_kStable dual (layer_kStable hE hVk k)) hx
    show WithLp.ofLp (TY x) ∈ Lk
    rw [this]
    exact h2
  obtain ⟨C, hC⟩ := coefA_high hTY hLd hLs
  obtain ⟨K, hK⟩ := coefB_adm hE hU hV' hc' hgap' C
  set ℓ : D →ₗ[ℂ] ℂ := (innerₛₗ ℂ (WithLp.toLp 2 f)).comp (e.symm.toLinearMap ∘ₗ ι)
  have hℓ : ∀ y, ℓ y = ∑ c, inner ℂ (f c) (ι y c) := by
    intro y
    show inner ℂ (WithLp.toLp 2 f) (WithLp.toLp 2 (ι y)) = _
    rw [PiLp.inner_apply]
  have hfL : WithLp.toLp 2 f ∈ L := Submodule.mem_pi.2 fun c _ => hk c
  have hTsym : ∀ x y, inner ℂ (casimirK ε E x) y = inner ℂ x (casimirK ε E y) :=
    casimirK_inner_symm hUk
  obtain ⟨z, hzM, hz⟩ := coefA_toSum hTsym (coefB_locFin hE hV'.1 hV'.2.1) ℓ C
    (finiteDimensional_layer hV'.1 K) (layer_le_genSub K) (fun y hy θ hθ hyθ => hK y hy θ hθ hyθ)
    (fun y hy θ hθ hyθ => by
      refine hC _ hfL (WithLp.toLp 2 (ι y)) θ hθ ?_
      rw [hTYa, ← coefB_ι_casimirK dual (fun a b v hv => closure_E_mem_genSub a b hv) hι.2.2.1 hy,
        hyθ, map_smul]
      rfl)
  exact ⟨z, hzM, fun y hy => by rw [hz y hy, hℓ]⟩
end ReciprocityTheory.ChartRestriction.DS
