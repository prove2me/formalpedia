-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocGrStep.un_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:35:20.773587+00:00
-- url     : https://prove2.me/submissions/7c0077e4-b125-4e27-98c5-83bdc53239c7

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_6d.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMap
import Definitions.hex_9b.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedCohomologyOfFrame
import Definitions.hex_ae.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormRestrictionCocycle
import Definitions.hex_e2.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormCoboundaryRelation
import Definitions.hex_a8.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedVanishing
import Theorems.hex_d9.hex_c9.Thm_GlobalTheory_CompanionTheory_LocGrStep_ex_rep
import Theorems.hex_17.hex_3b.Thm_GlobalTheory_CompanionTheory_LocGrStep_sum_pull
import Theorems.hex_6d.hex_a6.Thm_GlobalTheory_CompanionTheory_LocGrStep_sum_delta
import Theorems.hex_d1.hex_89.Thm_GlobalTheory_CompanionTheory_LocGrStep_unA
import Theorems.hex_4d.hex_34.Thm_CrystallineSemistableComparison_Auxfc_E1
import Theorems.hex_b5.hex_44.Thm_CrystallineSemistableComparison_Pb_Cut_grConst_1
import Theorems.hex_2a.hex_ba.Thm_CrystallineSemistableComparison_Pb_Cut_isFil_1
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_CompanionTheory_ConeLocal_rep_add
import Theorems.hex_88.hex_cc.Thm_GlobalTheory_CompanionTheory_ConeLocal_rep_unique
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocGrStep
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
variable {d : ℕ}
variable {Fil : ℤ → IdF Φ.A} {E : Frame Φ (d + 1)} {σ : ∀ T : C, E.D ⟶ T} {r : ℤ}
  {π : ∀ n, CH.H (gr Fil r) n →ₗ[R] CH.H (gr (Fl Fil E) r) n}
  {ε : ∀ n, CH.H (gr (Fl Fil E) (r - 1)) n →ₗ[R] CH.H (gr Fil r) (n + 1)}
  {θ : ∀ n, CH.H (gr (Fl Fil E) r) n →ₗ[R] CH.H (gr (Fl Fil E) (r - 1)) n}
namespace GlobalTheory.CompanionTheory.LocGrStep
theorem _root_.solution (hF : IsFil Φ Fil) (hc : E.GrConst Fil) (P : Pack Fil E σ r π ε θ)
    (h0 : ∀ j, LG (Fl Fil E) (Cut.E1 E) Cut.can r j) (h1 : ∀ j, LG (Fl Fil E) (Cut.E1 E) Cut.can (r - 1) j)
    {k q : ℕ} (hr : r = k + 1 + q) (xa : Idx (k + 1) d → Φ.A.obj E.D) (xb : Idx k d → Φ.A.obj E.D)
    (hxa : ∀ I, xa I ∈ (Fil q).S E.D) (hxb : ∀ I, xb I ∈ (Fil q).S E.D)
    (h : Rep (Fil r) (Fil (r + 1)) (fun s => ∑ I : Idx (k + 1) d, E.form σ (Fin.succ ∘ I.1) (xa I) s +
      ∑ I : Idx k d, E.form σ (Fin.cons 0 (Fin.succ ∘ I.1)) (xb I) s) 0) :
    (∀ I, xa I ∈ (Fil ((q : ℤ) + 1)).S E.D) ∧ (∀ I, xb I ∈ (Fil ((q : ℤ) + 1)).S E.D) := by
  have hr'' : r = ((k + 1 : ℕ) : ℤ) + q := by rw [hr]; push_cast; ring
  have hr' : r - 1 = k + q := by rw [hr]; ring
  have hr3 : r = (k : ℤ) + ((q + 1 : ℕ) : ℤ) := by rw [hr]; push_cast; ring
  obtain ⟨b, hb⟩ := ex_rep hF E σ hc (k + 1) q r hr'' (fun I : Idx (k + 1) d => Fin.succ ∘ I.1) xa hxa
  obtain ⟨w, hw⟩ := ex_rep hF E σ hc (k + 1) q r hr'' (fun I : Idx k d => Fin.cons 0 (Fin.succ ∘ I.1)) xb hxb
  have hs : b + w = 0 := rep_unique (rep_add hb hw) h
  obtain ⟨a, ha⟩ := ex_rep (Cut.isFil_1 (E := E) hF) (Cut.E1 E) Cut.can (Cut.grConst_1 hc) k q (r - 1) hr'
    (fun I : Idx k d => I.1) xb hxb
  have e := sum_delta hF hc P hr xb hxb a w ha hw
  have eb : b = ε k a := by rw [e]; exact eq_neg_of_add_eq_zero_left hs
  have hπ : π (k + 1) b = 0 := (P.ex1 k b).2 ⟨a, eb.symm⟩
  obtain ⟨hxa', hb0⟩ := unA hF hc P h0 hr'' xa hxa b hb hπ
  refine ⟨hxa', ?_⟩
  have ea : ε k a = 0 := by rw [← eb, hb0]
  obtain ⟨a₂, rfl⟩ := (P.ex2 k a).1 ea
  obtain ⟨xc, hxc, hrep⟩ := ((h0 k).2 (q + 1) hr3).1 a₂
  obtain ⟨b₂, hb₂⟩ := ex_rep hF E σ hc k (q + 1) r hr3 (fun I : Idx k d => Fin.succ ∘ I.1) xc hxc
  have e2 := sum_pull hF hc P hr3 xc hxc _ _ hrep hb₂
  rw [← e2, P.ex3] at ha
  exact ((h1 k).2 q hr').2 xb hxb ha
end GlobalTheory.CompanionTheory.LocGrStep
