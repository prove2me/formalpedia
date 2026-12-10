-- Prove2me | solution 1 for GlobalTheory.LocM.Check.expo_hodge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T09:21:14.723737+00:00
-- url     : https://prove2.me/submissions/85d578e3-7b5a-4775-b659-35eadba14b6a

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_c6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProperToroidalModelStructureMap
import Definitions.hex_ed.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HomShInvOfGIso
import Theorems.hex_81.hex_cd.Thm_GlobalTheory_LocM_Check_mult_tau
import Theorems.hex_e8.hex_48.Thm_GlobalTheory_LocM_Check_mult_conj
import Theorems.hex_e6.hex_e5.Thm_GlobalTheory_LocM_Check_expo_tau
import Theorems.hex_89.hex_84.Thm_GlobalTheory_LocM_Check_expo_conj
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.BoundaryLocalData GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Check
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ}
namespace GlobalTheory.LocM.Check
theorem _root_.solution (ct : At S κ p) (t : D.what₂.Tau) :
    (∀ i, ct.expo (fun _ k => if k ≤ j then 1 else -1) (DV.tauEmb D t) i = 1) ∧
    ∀ i, ct.expo (fun _ k => if k ≤ j then 1 else -1) (conjEmb (DV.tauEmb D t)) i = 1 := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have h1 := i.2
    have h2 := mult_tau (S := S) t
    rw [expo_tau, if_pos (by omega)]
  · have h1 := i.2
    have h2 := mult_conj (S := S) t
    rw [expo_conj, if_neg (by omega), neg_neg]
end GlobalTheory.LocM.Check
