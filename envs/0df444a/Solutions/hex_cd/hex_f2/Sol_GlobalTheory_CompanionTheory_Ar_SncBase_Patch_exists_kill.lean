-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SncBase.Patch.exists_kill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:16:52.784134+00:00
-- url     : https://prove2.me/submissions/743404e6-4673-4a4d-8b36-a7bb2bc95ef5

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_34.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartOfSmoothCoords
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_77.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncPatchAtEachComponent
import Theorems.hex_76.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Patch_ev_eq_genMap
import Theorems.hex_43.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Patch_mem_asIdeal_iff
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.SncBase.Patch
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.SncBase.Patch
theorem _root_.solution {ξ : Sp Ω ⟶ X} (hξ : IsCptGen ξ) {V : X.Opens} (hV : IsAffineOpen V)
    [IsNoetherianRing Γ(X, V)] (p : Cpt ξ) (hp : p.1 ∈ V) (hη : genPt ξ ∈ V) :
    ∃ g : Γ(X, V), p.1 ∈ X.basicOpen g ∧ ∀ a, ev ξ V hη a = 0 → g * a = 0 := by
  classical
  have hl := hV.isLocalization_stalk ⟨p.1, hp⟩
  set P := (hV.primeIdealOf ⟨p.1, hp⟩).asIdeal with hP
  have key : ∀ a, ev ξ V hη a = 0 → ∃ m : P.primeCompl, (m : Γ(X, V)) * a = 0 := by
    intro a ha
    have h0 : X.presheaf.germ V p.1 hp a = 0 := by
      apply hξ.inj p
      rw [← ev_eq_genMap ξ hη p hp, ha, map_zero]
    exact (IsLocalization.map_eq_zero_iff P.primeCompl (X.presheaf.stalk (⟨p.1, hp⟩ : V).1) a).1 h0
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (RingHom.ker (ev ξ V hη)) :
    (RingHom.ker (ev ξ V hη)).FG)
  have fin : ∀ u : Finset Γ(X, V), (∀ a ∈ u, ev ξ V hη a = 0) →
      ∃ m : P.primeCompl, ∀ a ∈ u, (m : Γ(X, V)) * a = 0 := by
    intro u
    induction u using Finset.induction_on with
    | empty => exact fun _ => ⟨1, by simp⟩
    | insert b u _ ih =>
      intro h
      obtain ⟨m, hm⟩ := ih fun a ha => h a (Finset.mem_insert_of_mem ha)
      obtain ⟨m', hm'⟩ := key b (h b (Finset.mem_insert_self _ _))
      refine ⟨m * m', fun a ha => ?_⟩
      rcases Finset.mem_insert.1 ha with rfl | ha
      · rw [Submonoid.coe_mul, _root_.mul_assoc, hm', mul_zero]
      · rw [Submonoid.coe_mul, mul_right_comm, hm a ha, zero_mul]
  obtain ⟨m, hm⟩ := fin s fun a ha => by
    have : a ∈ RingHom.ker (ev ξ V hη) := hs ▸ Ideal.subset_span ha
    exact this
  refine ⟨m, ?_, fun a ha => ?_⟩
  · have h1 := mem_asIdeal_iff hV (hV.primeIdealOf ⟨p.1, hp⟩) m
    rw [hV.fromSpec_primeIdealOf] at h1
    by_contra hc
    exact m.2 (h1.2 hc)
  · have all : ∀ b ∈ Submodule.span Γ(X, V) (s : Set Γ(X, V)), (m : Γ(X, V)) * b = 0 := fun b hb => by
      induction hb using Submodule.span_induction with
      | mem x hx => exact hm x hx
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add, hx, hy, add_zero]
      | smul c x _ hx => rw [smul_eq_mul, mul_left_comm, hx, mul_zero]
    exact all a (by rw [hs]; exact ha)
end GlobalTheory.CompanionTheory.Ar.SncBase.Patch
