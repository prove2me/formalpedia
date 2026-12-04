-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.gen_ratio_isGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:42:34.199136+00:00
-- url     : https://prove2.me/submissions/01dc72ca-be9c-47d5-84bd-3721abcb95e0

import Definitions.hex_17.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExtVPf
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_7f.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExtVHom
import Theorems.hex_ba.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull_iff
import Theorems.hex_6e.hex_95.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pullG__c55a375f4a97
import Theorems.hex_47.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div_pull_g
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi
variable {X A K₀ : Scheme.{0}} {L₁ : LB X} {L₂ : LB X} {L₀ : LB K₀}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {Xp : Scheme.{0}} {L₂' : LB Xp} (ψ : X ⟶ Xp) (F₁ : K₀ ⟶ X) (F₂ : K₀ ⟶ Xp)
    (ι : A ⟶ K₀) (jA : A ⟶ X) (h₁ : ι ≫ F₁ = jA) (h₂ : ι ≫ F₂ = jA ≫ ψ) (hL₀ : L₀.IsLB)
    (w₁ : LB.Iso L₀ (L₁.pull F₁)) (w₂ : LB.Iso L₀ (L₂'.pull F₂)) (p₁ : PGen w₁) (p₂ : PGen w₂)
    (r : LB.Gen ((LB.div (L₂'.pull ψ) L₁).pull jA))
    (hr : ∀ (Z : Scheme.{0}) (f : Z ⟶ A) (z : Z) (j : L₂'.ι) (k : L₁.ι) (k₂ : L₀.ι), ψ (jA (f z)) ∈ L₂'.U j →
        jA (f z) ∈ L₁.U k → ι (f z) ∈ L₀.U k₂ →
        gm f z _ (r.s (fun _ => ((fun _ => j), k))) = gw w₂ (f ≫ ι) z j k₂ * (gw w₁ (f ≫ ι) z k k₂)⁻¹) :
    r.IsGen := by
  have pt₁ : ∀ y, F₁ (ι y) = jA y := fun y => congrArg (fun g => g y) h₁
  have pt₂ : ∀ y, F₂ (ι y) = ψ (jA y) := fun y => congrArg (fun g => g y) h₂
  intro J J'
  apply unit_ext
  intro y hy
  have m₁ := (mem_pull_iff (M := LB.div (L₂'.pull ψ) L₁) jA J y).1 hy.1
  have m₂ := (mem_pull_iff (M := LB.div (L₂'.pull ψ) L₁) jA J' y).1 hy.2
  have a1 : ψ (jA y) ∈ L₂'.U ((J ⟨⟩).1 ⟨⟩) := (mem_pull_iff ψ _ (jA y)).1 m₁.1
  have a2 : ψ (jA y) ∈ L₂'.U ((J' ⟨⟩).1 ⟨⟩) := (mem_pull_iff ψ _ (jA y)).1 m₂.1
  obtain ⟨k₂, hk₂⟩ := exists_chart hL₀ (ι y)
  have v₁ : gm (𝟙 A) y (((LB.div (L₂'.pull ψ) L₁).pull jA).U J) (r.s J) =
      gw w₂ (𝟙 A ≫ ι) y ((J ⟨⟩).1 ⟨⟩) k₂ * (gw w₁ (𝟙 A ≫ ι) y (J ⟨⟩).2 k₂)⁻¹ :=
    hr A (𝟙 A) y ((J ⟨⟩).1 ⟨⟩) (J ⟨⟩).2 k₂ a1 m₁.2 hk₂
  have v₂ : gm (𝟙 A) y (((LB.div (L₂'.pull ψ) L₁).pull jA).U J') (r.s J') =
      gw w₂ (𝟙 A ≫ ι) y ((J' ⟨⟩).1 ⟨⟩) k₂ * (gw w₁ (𝟙 A ≫ ι) y (J' ⟨⟩).2 k₂)⁻¹ :=
    hr A (𝟙 A) y ((J' ⟨⟩).1 ⟨⟩) (J' ⟨⟩).2 k₂ a2 m₂.2 hk₂
  rw [gm_res _ y _ hy, map_mul, gm_res _ y _ hy, gm_div_pull_g jA y J J' hy, v₁, v₂]
  have q₂ := p₂ A (𝟙 A ≫ ι) y ((J ⟨⟩).1 ⟨⟩) ((J' ⟨⟩).1 ⟨⟩) k₂ k₂ (by show F₂ (ι y) ∈ _; rw [pt₂]; exact a1)
    (by show F₂ (ι y) ∈ _; rw [pt₂]; exact a2) hk₂ hk₂
  have q₁ := p₁ A (𝟙 A ≫ ι) y (J ⟨⟩).2 (J' ⟨⟩).2 k₂ k₂ (by show F₁ (ι y) ∈ _; rw [pt₁]; exact m₁.2)
    (by show F₁ (ι y) ∈ _; rw [pt₁]; exact m₂.2) hk₂ hk₂
  rw [gm_self hL₀ (𝟙 A ≫ ι) y hk₂, inv_one, mul_one] at q₁ q₂
  have c₂ : (𝟙 A ≫ ι) ≫ F₂ = jA ≫ ψ := by rw [Category.id_comp, h₂]
  have c₁ : (𝟙 A ≫ ι) ≫ F₁ = jA := by rw [Category.id_comp, h₁]
  rw [q₁, q₂, c₁, c₂, gm_pullG' ψ jA y _ _ ⟨m₁.1, m₂.1⟩]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
