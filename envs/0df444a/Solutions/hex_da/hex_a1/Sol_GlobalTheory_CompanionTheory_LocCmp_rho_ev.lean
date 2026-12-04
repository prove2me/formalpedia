-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocCmp.rho_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:57:08.123927+00:00
-- url     : https://prove2.me/submissions/6896663b-526d-4ba1-939f-bd79a8f39e96

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ed.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMapStatement
import Definitions.hex_c3.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHBijOfRes
import Theorems.hex_e8.hex_bb.Thm_GlobalTheory_CompanionTheory_LocCmp_etaH_j
import Theorems.hex_82.hex_f1.Thm_GlobalTheory_CompanionTheory_LocCmp_etaH_X
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_35.hex_3f.Thm_GlobalTheory_CompanionTheory_GrpMain_Res_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocCmp
variable {R : Type} [CommRing R] {C C' : Type 1} [Category.{0} C] [Category.{0} C']
  {Φ : PDF R C} {Φ' : PDF R C'} {c : IdF Φ'.A}
variable (m : QMor Φ Φ' c) {d : ℕ} {E : Frame Φ (d + 1)} {E' : Frame Φ' (d + 1)}
  {e : E.D ⟶ m.G.obj E'.D} (he : m.Fr E E' e) (Q : Poly Φ) (Q' : Poly Φ')
namespace GlobalTheory.CompanionTheory.LocCmp
theorem _root_.solution (X : Pt E') (cc : ℕ →₀ Φ.A.obj (m.G.obj X.T)) (y : ℕ →₀ Φ'.A.obj X.T)
    (h : ∀ k, m.ρ X.T (cc k) = Ideal.Quotient.mk _ (y k)) :
    m.ρ (Q'.P X.T) ((Φ.A.map (etaH m Q Q' he X)).hom
        (cc.sum fun k u => (Φ.A.map (Q.j (m.G.obj X.T))).hom u * Φ.dp k (Q.X (m.G.obj X.T)))) =
      Ideal.Quotient.mk _ (y.sum fun k u => (Φ'.A.map (Q'.j X.T)).hom u * Φ'.dp k (Q'.X X.T)) := by
  classical
  rw [Finsupp.sum_of_support_subset cc (Finset.subset_union_left (s₂ := y.support)) _ (by intros; simp),
    Finsupp.sum_of_support_subset y (Finset.subset_union_right (s₁ := cc.support)) _ (by intros; simp),
    map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul, map_mul]
  congr 1
  · rw [← Cut.mapA_comp, etaH_j]
    exact m.nat (Q'.j X.T) (cc k) (y k) (h k)
  · rw [Φ.dp_map _ k (Q.X_mem _)]
    exact m.dp _ k _ _ (Φ.J.map_mem _ (Q.X_mem _)) (Q'.X_mem _) (etaH_X m Q Q' he X)
end GlobalTheory.CompanionTheory.LocCmp
