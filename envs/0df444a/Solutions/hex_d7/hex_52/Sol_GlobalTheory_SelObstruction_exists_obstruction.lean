-- Prove2me | solution 1 for GlobalTheory.SelObstruction.exists_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:23:36.470128+00:00
-- url     : https://prove2.me/submissions/f828b0c0-0d08-4af9-b833-1a26d9fcb602

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_ab.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConditionAboveLCoeffMapFunctorial
import Definitions.hex_5f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConditionAboveLSaturatedOfSelmerSetup
import Definitions.hex_79.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerFunctorLeftExactTorsionCoefficients
import Definitions.hex_48.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepOnEqOfEqOne
import Definitions.hex_ff.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlobalEulerChar
import Definitions.hex_82.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptySubquotEquiv
import Definitions.hex_37.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H0TwDualEqZero
import Definitions.hex_03.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelAllLeInf
import Definitions.hex_bd.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfComm
import Definitions.hex_52.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalDegreeSum
import Definitions.hex_79.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerObstructionLeResidualSelmerSimpleExtension
import Theorems.hex_9a.hex_bd.Thm_GlobalTheory_SelObstruction_IsConn_sub
import Theorems.hex_bb.hex_37.Thm_GlobalTheory_SelObstruction_IsConn_res
import Theorems.hex_bd.hex_79.Thm_GlobalTheory_SelObstruction_exists_isConn
import Theorems.hex_6d.hex_1c.Thm_GlobalTheory_SelObstruction_IsConn_lift
import Theorems.hex_28.hex_b9.Thm_GlobalTheory_SelObstruction_IsConn_eq_zero
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_0c.hex_af.Thm_GlobalTheory_SelFun_selMaps_res_map
import Theorems.hex_f5.hex_93.Thm_GlobalTheory_SelLeftExact_exists_lift
import Theorems.hex_0d.hex_df.Thm_GlobalTheory_SelLeftExact_mk_eq_zero_iff
import Theorems.hex_7a.hex_cd.Thm_ReciprocityTheory_Gal_mem_Sel
import Theorems.hex_c4.hex_e9.Thm_Reformulated_AutPerF_Bst_mk_eq_zero_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.SelObstruction
open GlobalTheory.SelLeftExact
variable {R Γ M' M M'' : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ]
  [AddCommGroup M'] [Module R M'] [TopologicalSpace M'] [DiscreteTopology M']
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [AddCommGroup M''] [Module R M''] [TopologicalSpace M''] [DiscreteTopology M'']
  (ρ' : Representation R Γ M') (ρ : Representation R Γ M) (ρ'' : Representation R Γ M'')
  (u : M' →ₗ[R] M) (w : M →ₗ[R] M'')
variable {ρ' ρ ρ'' u w}
variable (hu : ∀ g m, u (ρ' g m) = ρ g (u m)) (hw : ∀ g m, w (ρ g m) = ρ'' g (w m))
  (hinj : Function.Injective u) (hex : Function.Exact u w) (hsurj : Function.Surjective w) (hc : ContAction ρ)
variable {I : Type} {D : I → Type} [∀ i, Group (D i)] [∀ i, TopologicalSpace (D i)]
  (φ : ∀ i, D i →* Γ) (hφ : ∀ i, Continuous (φ i))
include hinj hex hsurj hc
namespace GlobalTheory.SelObstruction
theorem _root_.solution [ContinuousMul Γ] (L' : LocCond ρ' φ) (L : LocCond ρ φ) (L'' : LocCond ρ'' φ)
    (hL : ∀ i, ∀ x ∈ L' i, mapH1 (ρ'.comp (φ i)) (ρ.comp (φ i)) u continuous_of_discreteTopology
      (fun g m => hu (φ i g) m) x ∈ L i)
    (hL' : ∀ i, ∀ y ∈ L'' i, ∃ x ∈ L i, mapH1 (ρ.comp (φ i)) (ρ''.comp (φ i)) w continuous_of_discreteTopology
      (fun g m => hw (φ i g) m) x = y) :
    ∃ f : Sel ρ'' φ hφ L'' → Sha2 ρ' φ hφ × Cok ρ' φ hφ L', ∀ x x', f x = f x' →
      ∃ a ∈ Sel ρ φ hφ L, mapH1 ρ ρ'' w continuous_of_discreteTopology hw a = x.1 - x'.1 := by
  have hci : ∀ i, ContAction (ρ.comp (φ i)) := fun i => hc.comp (((hφ i).comp continuous_fst).prodMk continuous_snd)
  choose δ hδ using exists_isConn hu hw hinj hex hsurj hc
  have hδ0 : ∀ x : Sel ρ'' φ hφ L'', δ x.1 ∈ Sha2 ρ' φ hφ := fun x => (Submodule.mem_iInf _).2 fun i => by
    obtain ⟨y, -, hy⟩ := hL' i _ ((mem_Sel _ _ _ _ _).1 x.2 i)
    have := (hδ x.1).res (φ i) (hφ i)
    rw [← hy] at this
    exact this.eq_zero (fun g m => hu (φ i g) m) _ hinj hex hsurj (hci i)
  let δ' : Sel ρ'' φ hφ L'' → Sha2 ρ' φ hφ := fun x => ⟨_, hδ0 x⟩
  have key : ∀ x : Sel ρ'' φ hφ L'', ∃ (a : H1 ρ) (p : ∀ i, H1 (ρ'.comp (φ i))),
      mapH1 ρ ρ'' w continuous_of_discreteTopology hw a = x.1 - (Function.invFun δ' (δ' x)).1 ∧
      ∀ i, resH1 ρ (φ i) (hφ i) a - mapH1 (ρ'.comp (φ i)) (ρ.comp (φ i)) u continuous_of_discreteTopology
        (fun g m => hu (φ i g) m) (p i) ∈ L i := fun x => by
    have e : δ' (Function.invFun δ' (δ' x)) = δ' x := Function.invFun_eq ⟨x, rfl⟩
    have h1 := (hδ x.1).sub (hδ (Function.invFun δ' (δ' x)).1)
    rw [show δ (Function.invFun δ' (δ' x)).1 = δ x.1 from congrArg Subtype.val e, sub_self] at h1
    obtain ⟨a, ha⟩ := h1.lift hu hw hex
    have h2 : ∀ i, ∃ p, resH1 ρ (φ i) (hφ i) a - mapH1 (ρ'.comp (φ i)) (ρ.comp (φ i)) u continuous_of_discreteTopology
        (fun g m => hu (φ i g) m) p ∈ L i := fun i => by
      obtain ⟨y, hy, hy'⟩ := hL' i _ ((mem_Sel _ _ _ _ _).1 (x - Function.invFun δ' (δ' x)).2 i)
      obtain ⟨p, hp⟩ := exists_lift (ρ'.comp (φ i)) (ρ.comp (φ i)) (ρ''.comp (φ i)) u (fun g m => hu (φ i g) m) hinj w
        (fun g m => hw (φ i g) m) (fun m hm => (hex m).1 hm) (hci i)
        (fun m _ => (hsurj m).imp fun _ h => h.symm) (resH1 ρ (φ i) (hφ i) a - y) (by
          rw [map_sub, hy', ← selMaps_res_map, ha, sub_eq_zero]
          rfl)
      exact ⟨p, by rw [hp, sub_sub_cancel]; exact hy⟩
    choose p hp using h2
    exact ⟨a, p, ha, hp⟩
  choose a p ha hp using key
  refine ⟨fun x => (δ' x, Submodule.Quotient.mk (Submodule.Quotient.mk (p x))), fun x x' h => ?_⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain ⟨b, hb⟩ := (Submodule.Quotient.eq _).1 h2
  have hb' : res1 ρ' φ hφ b - (p x - p x') ∈ Submodule.pi Set.univ L' := (Submodule.Quotient.eq _).1 hb
  refine ⟨a x - a x' - mapH1 ρ' ρ u continuous_of_discreteTopology hu b, (mem_Sel _ _ _ _ _).2 fun i => ?_, ?_⟩
  · have h3 := (L i).sub_mem ((L i).sub_mem (hp x i) (hp x' i)) (hL i _ (hb' i trivial))
    convert h3 using 1
    rw [map_sub, map_sub, selMaps_res_map, Pi.sub_apply, Pi.sub_apply, map_sub, map_sub, res1, LinearMap.pi_apply]
    abel
  · have h3 : mapH1 ρ ρ'' w continuous_of_discreteTopology hw
        (mapH1 ρ' ρ u continuous_of_discreteTopology hu b) = 0 := by
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      exact (mk_eq_zero_iff ρ'' _).2 ⟨0, fun g => by
        rw [map_zero, sub_zero]; exact hex.apply_apply_eq_zero _⟩
    rw [map_sub, map_sub, h3, ha, ha, show δ' x = δ' x' from h1]
    abel
end GlobalTheory.SelObstruction
