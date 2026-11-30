-- Prove2me | solution 1 for PositivityTheory.HtPt.Famproj.factor_of_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:58:53.828529+00:00
-- url     : https://prove2.me/submissions/d7f1e28e-a55a-4467-bb88-2959e286b080

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_ba.hex_e4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FamprojAlg
import Theorems.hex_87.hex_6d.Thm_PositivityTheory_HtPt_Famproj_exists_smul_mem
import Theorems.hex_30.hex_9d.Thm_PositivityTheory_HtPt_Famproj_exists_smul_le
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_exists_smul_mem
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Famproj
open NumberField GlobalTheory.CompanionTheory.Ar.HT
variable {A Ω V : Type} [CommRing A] [Field Ω] [Algebra A Ω] [AddCommGroup V] [Module Ω V] [Module A V]
  [IsScalarTower A Ω V]
namespace PositivityTheory.HtPt.Famproj
theorem _root_.solution (hA : Function.Injective (algebraMap A Ω)) (m : Ideal A) [hm : m.IsPrime] (R : Subring Ω)
    (hR : ∀ r ∈ R, ∃ t ∉ m, ∃ a : A, algebraMap A Ω t * r = algebraMap A Ω a) (M : Submodule A V) (hM : M.FG)
    {r : ℕ} (b : Fin r → V) (hb : LinearIndependent Ω b)
    (he : Submodule.span R (M : Set V) = Submodule.span R (Set.range b)) :
    ∃ (N : Type) (_ : AddCommGroup N) (_ : Module A N) (_ : Module.Projective A N)
      (f : M →ₗ[A] N) (g : N →ₗ[A] M) (t : A), t ∉ m ∧ ∀ x, g (f x) = t • x := by
  have h1 : (1 : A) ∉ m := fun h => hm.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have hbA : LinearIndependent A b := by
    refine hb.restrict_scalars ?_
    intro x y hxy
    apply hA
    simpa [Algebra.smul_def] using hxy
  set M' := Submodule.span A (Set.range b) with hM'
  haveI : Module.Free A M' := Module.Free.of_basis (Module.Basis.span hbA)
  have hM'fg : M'.FG := Submodule.fg_span (Set.finite_range b)
  obtain ⟨t, ht, hto⟩ := exists_smul_le m hM (N := M') (fun x hx => exists_smul_mem m R hR M' (by
    have hx' : x ∈ Submodule.span R (Set.range b) := he ▸ Submodule.subset_span hx
    exact Submodule.span_mono (Submodule.subset_span (R := A)) hx'))
  have hback : ∀ y ∈ M', ∃ s ∉ m, s • y ∈ M := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      refine exists_smul_mem m R hR M ?_
      rw [he]
      exact Submodule.subset_span hz
    | zero => exact ⟨1, h1, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨t1, ht1, hy1⟩ := hy
      obtain ⟨t2, ht2, hz2⟩ := hz
      refine ⟨t1 * t2, fun h => (hm.mem_or_mem h).elim ht1 ht2, ?_⟩
      rw [smul_add]
      apply M.add_mem
      · rw [mul_comm, mul_smul]
        exact M.smul_mem _ hy1
      · rw [mul_smul]
        exact M.smul_mem _ hz2
    | smul a y _ hy =>
      obtain ⟨s, hs, hsy⟩ := hy
      exact ⟨s, hs, by rw [smul_comm]; exact M.smul_mem _ hsy⟩
  obtain ⟨t', ht', hto'⟩ := exists_smul_le m hM'fg (N := M) hback
  let f : M →ₗ[A] M' := LinearMap.codRestrict M' (t • M.subtype) (fun x => by simpa using hto x x.2)
  let g : M' →ₗ[A] M := LinearMap.codRestrict M (t' • M'.subtype) (fun y => by simpa using hto' y y.2)
  refine ⟨M', inferInstance, inferInstance, Module.Projective.of_free, f, g, t' * t,
    fun h => (hm.mem_or_mem h).elim ht' ht, fun x => ?_⟩
  apply Subtype.ext
  simp [f, g, smul_smul]
end PositivityTheory.HtPt.Famproj
