-- Prove2me | solution 1 for GlobalTheory.isThB_galB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:20:46.224013+00:00
-- url     : https://prove2.me/submissions/9c4e2783-2c1d-41dc-9b88-47885e7d0713

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_85.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpecialLinearGroupIntMapZmodSurjective
import Definitions.hex_e2.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspFunctionalValueGalBEquivariant
import Theorems.hex_91.hex_61.Thm_GlobalTheory_ThGal_exp_gal
import Theorems.hex_ea.hex_50.Thm_GlobalTheory_ThGal_gal_algebraMap
import Theorems.hex_3f.hex_d3.Thm_GlobalTheory_ThGal_map_mul_gal
import Theorems.hex_9c.hex_4f.Thm_GlobalTheory_ThGal_map_sub_gal
import Theorems.hex_46.hex_43.Thm_GlobalTheory_ThGal_theta_map
import Theorems.hex_99.hex_f2.Thm_GlobalTheory_ThGal_cgA_map
import Theorems.hex_58.hex_76.Thm_GlobalTheory_ThGal_prim_map
import Theorems.hex_ef.hex_84.Thm_GlobalTheory_ThGal_inv_gal
import Theorems.hex_b3.hex_de.Thm_GlobalTheory_ThGal_exists_twist
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
open scoped MatrixGroups
open GlobalTheory
open GlobalTheory.KZ GlobalTheory.Glue
namespace GlobalTheory
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (A : ValuationSubring Ω) (N l : ℕ) [Fact l.Prime] (n w : ℕ) (s : Ω ≃ₐ[ℚ] Ω), (l : Ω) ∈ A.nonunits → (∀ x, x ∈ A ↔ s x ∈ A) → ∀ b : X.Fn l, b ∈ X.B N l w → ∀ φ : HahnSeries ℚ Ω,
  IsThB X A N l n b φ → IsThB X A N l n (X.galB l s b) (HahnSeries.map φ (s : Ω →+* Ω)) := by
  intro Ω _ _ _ ε X A N l _ n w s _ hA b _ φ hb
  obtain ⟨f, hfI, hcls, hδ, hdl⟩ := hb
  have hl : 0 < l := (Fact.out : l.Prime).pos
  have hf : ((Units.map (X.gal s).toMonoidHom f : X.Kˣ) : X.K) = X.gal s f := rfl
  refine ⟨Units.map (X.gal s).toMonoidHom f, ?_, ?_, ?_, ?_⟩
  · rw [hf]; exact ThGal.inv_gal X s _ _ hfI
  · have hu : (![(![1, 0] : Fin 2 → ℤ_[l]) 0,
        (cyclotomicCharacter Ω l s.toRingEquiv : ℤ_[l]) * (![1, 0] : Fin 2 → ℤ_[l]) 1] : Fin 2 → ℤ_[l]) = ![1, 0] := by
      funext i; fin_cases i <;> simp
    have hg : X.galB l s b ![1, 0] = X.kmap l (X.gal s) (b ![(![1, 0] : Fin 2 → ℤ_[l]) 0,
        (cyclotomicCharacter Ω l s.toRingEquiv : ℤ_[l]) * (![1, 0] : Fin 2 → ℤ_[l]) 1]) := rfl
    rw [hu] at hg
    rw [AdicCompletion.eval_apply] at hcls
    rw [hg, AdicCompletion.eval_apply, Tower.kmap]
    erw [AdicCompletion.map_val_apply]
    rw [hcls]
    simp [Tower.cls, LinearMap.reduceModIdeal_apply]
  · intro δ hδ1 hδ2
    obtain ⟨δ', h1, h2, hrec⟩ := ThGal.exists_twist X s N l n hl f hfI δ hδ1 hδ2
    obtain ⟨g, hg, hfg⟩ := hδ δ' h1 h2
    refine ⟨X.gal s g, ThGal.inv_gal X s _ _ hg, ?_⟩
    rw [hf, ← hrec, ← map_mul, hfg, map_pow]
  · obtain ⟨hφ, a, c, κ, hκ, hfa, ha, hc, hcg⟩ := hdl
    refine ⟨fun r => by simpa using (hA _).1 (hφ r), X.gal s a, X.gal s c, s κ, by simpa using hκ, ?_, ?_, ?_, ?_⟩
    · rw [hf, ← ThGal.gal_algebraMap, ← map_mul, ← map_mul, hfa]
    · rw [ThGal.exp_gal]; exact ThGal.prim_map A s hA _ ha
    · rw [ThGal.exp_gal]; exact ThGal.prim_map A s hA _ hc
    · intro r
      rw [ThGal.exp_gal, ThGal.exp_gal, ← ThGal.map_mul_gal, ← ThGal.map_mul_gal, ThGal.theta_map, ThGal.theta_map,
        ← ThGal.map_mul_gal, ← ThGal.map_mul_gal, ← ThGal.map_sub_gal, HahnSeries.map_coeff, HahnSeries.map_coeff]
      exact ThGal.cgA_map A s hA l n _ _ (hcg r)
end GlobalTheory
