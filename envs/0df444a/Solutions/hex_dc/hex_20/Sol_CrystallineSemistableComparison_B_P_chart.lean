-- Prove2me | solution 1 for CrystallineSemistableComparison.B.P.chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T17:37:05.263011+00:00
-- url     : https://prove2.me/submissions/6c7fe727-0dba-4328-a83d-2cb57744ad47

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_93.hex_0a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FRiCalc
import Definitions.hex_6e.hex_13.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FChart
import Theorems.hex_21.hex_77.Thm_CrystallineSemistableComparison_B_chPhi_equiv
import Theorems.hex_11.hex_9f.Thm_CrystallineSemistableComparison_Auxfb_hom_ext
import Theorems.hex_ed.hex_33.Thm_CrystallineSemistableComparison_B_P_ri_calc
import Theorems.hex_bc.hex_f9.Thm_CrystallineSemistableComparison_P_rel
import Theorems.hex_35.hex_09.Thm_CrystallineSemistableComparison_P_upTo_alg
import Theorems.hex_35.hex_3f.Thm_GlobalTheory_CompanionTheory_GrpMain_Res_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
namespace CrystallineSemistableComparison.B.P
theorem _root_.solution : ∀ {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C'] (F : C ⥤ ModuleCat.{w} R) (G : C' ⥤ C) {A : Type} (Q : A → C → Prop) (s : R) (n : ℕ), (∀ α ⦃T T' : C⦄, (T ⟶ T') → Q α T → Q α T') → (∀ T, ∃ α, Q α T) → (∀ S : Set A, S.Nonempty → ∃ (C₁ : Type u) (_ : Category.{v} C₁) (C₁' : Type u') (_ : Category.{v'} C₁') (ι : C₁ ⥤ C) (ι' : C₁' ⥤ C') (G₁ : C₁' ⥤ C₁), Onto ι (fun T => ∀ α ∈ S, Q α T) ∧ Onto ι' (fun T => ∀ α ∈ S, Q α (G.obj T)) ∧ Nonempty (G₁ ⋙ ι ≅ ι' ⋙ G) ∧ RI s (n + 1) (ι ⋙ F) G₁) → RI (s ^ (2 * n + 3)) n F G := by
  intro R _ C _ C' _ F G A Q s n hQ hA hS
  let π := chPi Q hQ hA
  have key : ∀ S : ChI A, RI s (n + 1) (StructuredArrow.proj S π ⋙ F) (StructuredArrow.pre S G π) := by
    intro S
    obtain ⟨C₁, _, C₁', _, ι, ι', G₁, hO, hO', ⟨e⟩, hR⟩ := hS S.1 S.2
    have hO2 : Onto ι (fun T => S.1 ⊆ (π.obj T).1) := hO
    have hO2' : Onto ι' (fun T => S.1 ⊆ ((G ⋙ π).obj T).1) := hO'
    let Φ := chPhi π S ι hO2.mem
    let Φ' := chPhi (G ⋙ π) S ι' hO2'.mem
    let X := StructuredArrow.proj S π ⋙ F
    have h1 : RI 1 (n + 1) X Φ := (P.ri_calc X Φ (𝟭 _) 1 1 (n + 1)).2.2.2.2.2.1 (chPhi_equiv π S ι hO2)
    have h2 : RI s (n + 1) (Φ ⋙ X) G₁ := hR
    have h3 : RI (1 * s) (n + 1) X (G₁ ⋙ Φ) := (P.ri_calc X Φ G₁ 1 s (n + 1)).1 h1 h2
    have iso : G₁ ⋙ Φ ≅ Φ' ⋙ StructuredArrow.pre S G π :=
      NatIso.ofComponents (fun T => StructuredArrow.isoMk (e.app T) (Subsingleton.elim _ _))
        (fun f => StructuredArrow.hom_ext _ _ (e.hom.naturality f))
    have h4 : RI (1 * s) (n + 1) X (Φ' ⋙ StructuredArrow.pre S G π) :=
      (P.ri_calc X (G₁ ⋙ Φ) (𝟭 _) (1 * s) 1 (n + 1)).2.2.2.2.1 _ iso h3
    have h5 : RI 1 (n + 1) (StructuredArrow.pre S G π ⋙ X) Φ' :=
      (P.ri_calc (StructuredArrow.pre S G π ⋙ X) Φ' (𝟭 _) 1 1 (n + 1)).2.2.2.2.2.1 (chPhi_equiv (G ⋙ π) S ι' hO2')
    have h6 := (P.ri_calc X (StructuredArrow.pre S G π) Φ' 1 (1 * s) (n + 1)).2.2.1 h5 h4
    rwa [one_mul, one_mul] at h6
  intro j hj
  have h := CrystallineSemistableComparison.P.rel π (Mor.restrict F G) s j (fun S q hq => key S q (by omega))
  have he : s ^ (2 * n + 3) = s ^ (2 * j + 3) * s ^ (2 * (n - j)) := by
    rw [← pow_add]; congr 1; omega
  rw [he]
  exact (CrystallineSemistableComparison.P.upTo_alg _ LinearMap.id _ _).2.2.2.1 h
end CrystallineSemistableComparison.B.P
