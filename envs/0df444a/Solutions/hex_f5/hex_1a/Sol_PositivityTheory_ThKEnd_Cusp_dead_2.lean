-- Prove2me | solution 2 for PositivityTheory.ThKEnd.Cusp.dead
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:24:47.252813+00:00
-- url     : https://prove2.me/submissions/71bbf2ea-77b2-49d6-9cdf-fd40137b7112

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_f0.hex_b5.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ZariskiLocallyAffineLine
import Theorems.hex_7a.hex_e1.Thm_PositivityTheory_ThKEnd_Cusp_kills_interior
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp
open Filter Topology GlobalTheory.WeilM
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
variable {k : Type} [Field k] [TopologicalSpace k] [Module k V] [ContinuousSMul k V]
variable [NeBot (𝓝[≠] (0 : k))]
namespace PositivityTheory.ThKEnd.Cusp
theorem _root_.solution {Λ₀ : AddSubgroup V} (ho : IsOpen (Λ₀ : Set V)) (hc : IsCompact (Λ₀ : Set V)) (l : (V → ℂ) →ₗ[ℂ] ℂ) {U : Set V}
    (hU : Kills l U) (Y₀ : V) (A B : V → V →ₗ[k] V) (hA : ∀ v, ContinuousAt (fun p : V × V => A p.1 p.2) (Y₀, v))
    (hB : ∀ v, ContinuousAt (fun p : V × V => B p.1 p.2) (Y₀, v)) (hA0 : ∀ v, A Y₀ (A Y₀ v) = 0) (hB0 : ∀ v, B Y₀ (B Y₀ v) = 0)
    (hAB : ∀ v, A Y₀ (B Y₀ v) = B Y₀ (A Y₀ v))
    (h : ∀ᶠ Y in 𝓝 Y₀, Y ∈ U ∨ ((∀ v, A Y (A Y v) = 0) ∧ (∀ v, B Y (B Y v) = 0) ∧ Y + B Y Y + A Y (Y + B Y Y) = Y ∧
      ∃ c : ℂ, c ≠ 1 ∧ ∀ φ ∈ SB V, l (fun y => φ (y + B Y y + A Y (y + B Y y))) = c * l φ)) : ∃ Ω ∈ 𝓝 Y₀, Kills l Ω := by
  have cA : Continuous (A Y₀) := continuous_iff_continuousAt.2 fun v =>
    ContinuousAt.comp (g := fun p : V × V => A p.1 p.2) (f := fun w => (Y₀, w)) (hA v) (by fun_prop)
  have cB : Continuous (B Y₀) := continuous_iff_continuousAt.2 fun v =>
    ContinuousAt.comp (g := fun p : V × V => B p.1 p.2) (f := fun w => (Y₀, w)) (hB v) (by fun_prop)
  let Λ : AddSubgroup V := Λ₀ ⊓ Λ₀.comap (A Y₀).toAddMonoidHom ⊓ Λ₀.comap (B Y₀).toAddMonoidHom ⊓
    Λ₀.comap ((A Y₀).comp (B Y₀)).toAddMonoidHom
  have hm : ∀ v, v ∈ Λ ↔ ((v ∈ Λ₀ ∧ A Y₀ v ∈ Λ₀) ∧ B Y₀ v ∈ Λ₀) ∧ A Y₀ (B Y₀ v) ∈ Λ₀ := fun v => Iff.rfl
  have ho' : IsOpen (Λ : Set V) :=
    ((ho.inter (ho.preimage cA)).inter (ho.preimage cB)).inter (ho.preimage (cA.comp cB))
  have hc' : IsCompact (Λ : Set V) := hc.of_isClosed_subset (Λ.isClosed_of_isOpen ho') fun v hv => ((hm v).1 hv).1.1.1
  have eA : ∀ᶠ Y in 𝓝 Y₀, ∀ v ∈ (Λ : Set V), A Y v ∈ Λ :=
    hc'.eventually_forall_of_forall_eventually fun v hv => (hA v).eventually_mem (ho'.mem_nhds (by
      obtain ⟨⟨⟨_, a2⟩, _⟩, a4⟩ := (hm v).1 hv
      refine (hm _).2 ⟨⟨⟨a2, ?_⟩, ?_⟩, ?_⟩
      · rw [hA0]; exact zero_mem _
      · rwa [← hAB]
      · rw [← hAB, hA0]; exact zero_mem _))
  have eB : ∀ᶠ Y in 𝓝 Y₀, ∀ v ∈ (Λ : Set V), B Y v ∈ Λ :=
    hc'.eventually_forall_of_forall_eventually fun v hv => (hB v).eventually_mem (ho'.mem_nhds (by
      obtain ⟨⟨⟨_, _⟩, a3⟩, a4⟩ := (hm v).1 hv
      refine (hm _).2 ⟨⟨⟨a3, a4⟩, ?_⟩, ?_⟩
      · rw [hB0]; exact zero_mem _
      · rw [hB0, map_zero]; exact zero_mem _))
  have key : ∀ C : V →ₗ[k] V, (∀ v ∈ (Λ : Set V), C v ∈ Λ) → (∀ v, C (C v) = 0) → ∀ v, v + C v ∈ Λ ↔ v ∈ Λ := fun C h1 h2 v =>
    ⟨fun e => by
      have := sub_mem e (h1 _ e)
      rwa [map_add, h2, add_zero, add_sub_cancel_right] at this, fun e => add_mem e (h1 v e)⟩
  refine ⟨_, interior_mem_nhds.2 ((h.and eA).and eB), kills_interior (k := k) ho' hc' l hU fun Y hY => ?_⟩
  obtain ⟨⟨hY | ⟨a1, a2, a3, c, a4, a5⟩, b1⟩, b2⟩ := hY
  · exact Or.inl hY
  · exact Or.inr ⟨(LinearMap.id + A Y).comp (LinearMap.id + B Y), c, a4, a3, fun v => (key _ b1 a1 _).trans (key _ b2 a2 v), a5⟩
end PositivityTheory.ThKEnd.Cusp
