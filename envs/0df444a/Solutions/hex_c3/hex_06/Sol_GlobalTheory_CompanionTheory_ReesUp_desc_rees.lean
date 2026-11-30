-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ReesUp.desc_rees
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:27:37.403778+00:00
-- url     : https://prove2.me/submissions/eae5e5dd-70c1-4fcf-b105-abd47e395e31

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_e0.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompShiftZero
import Theorems.hex_f4.hex_77.Thm_GlobalTheory_CompanionTheory_ReesUp_ext_comp
import Theorems.hex_31.hex_38.Thm_GlobalTheory_CompanionTheory_ReesUp_d_eq_zero_iff
import Theorems.hex_13.hex_21.Thm_GlobalTheory_CompanionTheory_ReesUp_comp_X_zero
import Theorems.hex_ca.hex_ba.Thm_GlobalTheory_CompanionTheory_ReesUp_comp_X_succ
import Theorems.hex_37.hex_e7.Thm_GlobalTheory_CompanionTheory_ReesUp_d_shift
import Theorems.hex_99.hex_33.Thm_GlobalTheory_CompanionTheory_ReesUp_comp_unAug
import Theorems.hex_24.hex_71.Thm_GlobalTheory_CompanionTheory_ReesUp_X_smul_eq_zero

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ReesUp
open GlobalTheory.CatH (face toLast)
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} (Φ : Flt F)
namespace GlobalTheory.CompanionTheory.ReesUp
theorem _root_.solution (G : C' ⥤ C) (μ' ξ : R) (hμ : Φ.μ = μ' * ξ)
    (hξ : ∀ r T x, x ∈ (Φ.S r).S T → ξ • x ∈ (Φ.S (r + 1)).S T)
    (h : ∀ r, Desc μ' (Φ.S r).fn G) : Desc (X : ℤ[X]) Φ.rees G := by
  intro T
  let Ψ := (Φ.comap G).comap (StructuredArrow.proj T G)
  have hξ' : ∀ r T x, x ∈ (Ψ.S r).S T → ξ • x ∈ (Ψ.S (r + 1)).S T := fun r T' x hx => hξ r _ x hx
  have hμ' : Ψ.μ = μ' * ξ := hμ
  refine ⟨fun x => ?_, fun x hx => ?_, fun y hy => ?_, fun n y hy => ?_⟩
  · exact (d_eq_zero_iff Ψ 0 _).2 fun r => (h r T).1 (cv Φ x r)
  · refine X_smul_eq_zero Φ x fun r => ?_
    have h0 : μ' • cv Φ x r = 0 := (h r T).2.1 (cv Φ x r) (by
      rw [← comp_unAug Φ G T x r, hx]; rfl)
    have h1 : μ' • (cv Φ x r).1 = 0 := congrArg Subtype.val h0
    rw [hμ, mul_comm μ' ξ, mul_smul, h1, smul_zero]
  · have hy' := (d_eq_zero_iff Ψ 0 y).1 hy
    have := fun r => (h r T).2.2.1 (comp Ψ r y) (hy' r)
    choose z hz using this
    refine ⟨shiftV Φ fun r => ⟨ξ • (z r).1, hξ r T _ (z r).2⟩, ext_comp Ψ fun r => ?_⟩
    cases r with
    | zero =>
      rw [comp_X_zero Ψ]
      funext s
      exact Subtype.ext (map_zero (F.map (s.obj (Fin.last 0)).hom).hom)
    | succ r =>
      funext s
      apply Subtype.ext
      rw [comp_X_succ Ψ]
      have v : (F.map (s.obj (Fin.last 0)).hom).hom (z r).1 = μ' • (comp Ψ r y s).1 :=
        congrArg Subtype.val (congrFun (hz r) s)
      change (F.map (s.obj (Fin.last 0)).hom).hom (ξ • (z r).1) = _
      rw [map_smul, v, hμ', mul_comm μ' ξ, mul_smul]
  · have hy' := (d_eq_zero_iff Ψ (n + 1) y).1 hy
    have := fun r => (h r T).2.2.2 n (comp Ψ r y) (hy' r)
    choose x hx using this
    exact ⟨_, d_shift Ψ hμ' hξ' y x hx⟩
end GlobalTheory.CompanionTheory.ReesUp
