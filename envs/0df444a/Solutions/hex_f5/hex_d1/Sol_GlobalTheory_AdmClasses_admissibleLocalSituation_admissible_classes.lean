-- Prove2me | solution 1 for GlobalTheory.AdmClasses.admissibleLocalSituation_admissible_classes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:18:47.316667+00:00
-- url     : https://prove2.me/submissions/5780953c-53b6-4ecf-b081-3137c445148c

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
import Theorems.hex_e5.hex_fe.Thm_GlobalTheory_AdmClasses_adm_classes_of_flat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmClasses
open GlobalTheory.AdmLoc TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1)
open GlobalTheory.PhiGam GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace GlobalTheory.AdmClasses
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} (S : TopSit P), S.Closed → S.StdAdm →
    S.Lem0 S.Γ.W₀ ∧ ∀ c : ℕ, 1 ≤ c → c ≤ S.D.t → S.Lem0 (S.Γ.Wchi c) := by
  intro l _ P S hC hA
  refine ⟨?_, fun c h1 h2 => adm_classes_of_flat S hC hA (S.Γ.Wchi c) (hA.2 c h1 h2)⟩
  have : Module.Free S.O ↥S.Γ.T₀.L.T := S.Γ.T₀.L.free
  exact adm_classes_of_flat S hC hA S.Γ.W₀ hA.1
end GlobalTheory.AdmClasses
