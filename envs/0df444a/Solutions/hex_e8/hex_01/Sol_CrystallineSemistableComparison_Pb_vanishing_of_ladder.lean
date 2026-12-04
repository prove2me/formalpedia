-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.vanishing_of_ladder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:57:50.34771+00:00
-- url     : https://prove2.me/submissions/a232ceb0-6140-4688-8e66-c32d35c48918

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_ed.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMapStatement
import Definitions.hex_5b.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyVanishingShortExactStatement
import Definitions.hex_48.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyVanishingOfTrivialFrameStatement
import Definitions.hex_0e.hex_51.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_VanishingOfLadder
import Theorems.hex_58.hex_cf.Thm_CrystallineSemistableComparison_Pb_sq_sub
import Theorems.hex_f2.hex_07.Thm_CrystallineSemistableComparison_Pb_Poly_Ladder_mono
import Theorems.hex_4d.hex_34.Thm_CrystallineSemistableComparison_Auxfc_E1
import Theorems.hex_17.hex_16.Thm_CrystallineSemistableComparison_P_adj
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_7f.hex_ee.Thm_CrystallineSemistableComparison_Pb_Cut_ladder_truncation
import Theorems.hex_b1.hex_0f.Thm_GlobalTheory_T_cohomology_vanishing_of_trivial_frame
import Theorems.hex_89.hex_4a.Thm_GlobalTheory_T_cohomology_vanishing_short_exact
import Theorems.hex_53.hex_71.Thm_GlobalTheory_T_filtration_critical_comparison_map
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
noncomputable section
open CategoryTheory
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution (d : ℕ) : ∀ {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} (Q : Poly Φ)
    {a b : ℤ → IdF Φ.A} (E : Frame Φ d) (r : ℤ), Q.Ladder a b r →
    (∀ r', r - d ≤ r' → r' ≤ r → (a r').S E.D ≤ (b r').S E.D) → ∀ j, Subsingleton (CH.H (sq (a r) (b r)) j) := by
  induction d with
  | zero =>
    intro R _ C _ Φ Q a b E r hQ h j
    exact GlobalTheory.T.cohomology_vanishing_of_trivial_frame E (sq (a r) (b r)) (sq_sub _ _ _ (h r (by simp) le_rfl)) j
  | succ d ih =>
    intro R _ C _ Φ Q a b E r hQ h
    let σ : ∀ T : C, E.D ⟶ T := fun T => Classical.choice (E.ne T)
    obtain ⟨β, hi, hx, hs, -⟩ := GlobalTheory.T.filtration_critical_comparison_map Q E a b r (fun r' T => hQ.le r' T) (hQ.ca r le_rfl)
      (hQ.ca (r - 1) (by omega)) (hQ.cb r le_rfl) (hQ.cb (r - 1) (by omega))
    have hcut : ∀ r'' : ℤ, r'' ≤ r → r - (d + 1 : ℕ) ≤ r'' - d → ∀ j,
        Subsingleton (CH.H (Cut.Pσ Q σ ⋙ Cut.U E ⋙ sq (a r'') (b r'')) j) := by
      intro r'' hr hr' j
      have h1 : Subsingleton (CH.H (Cut.U E ⋙ sq (a r'') (b r'')) j) :=
        ih (Cut.Q1 Q) (Cut.E1 E) r'' (Cut.ladder_truncation Q (hQ.mono hr)) (fun r' h1 h2 => h r' (by omega) (by omega)) j
      exact (CrystallineSemistableComparison.P.adj (Cut.U E ⋙ sq (a r'') (b r'')) (Cut.Pσ Q σ) (Cut.U E) (Cut.adjPσ Q σ) j).2.subsingleton
    exact GlobalTheory.T.cohomology_vanishing_short_exact (Functor.whiskerLeft (Pt.Sσ σ) (Functor.whiskerRight (Cut.jNat (E := E) Q) (sq (a r) (b r))))
      (Functor.whiskerLeft (Pt.Sσ σ) β) (fun T => hi _) (fun T => hx _) (fun T => hs _)
      (hcut r le_rfl (by omega)) (hcut (r - 1) (by omega) (by omega))
end CrystallineSemistableComparison.Pb
