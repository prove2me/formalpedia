-- Prove2me | solution 1 for GlobalTheory.BesselCompare.NFlag_eMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:58:36.386562+00:00
-- url     : https://prove2.me/submissions/ca4c6a04-3c6d-4f2b-9005-febdc63a0afe

import Mathlib
import Definitions.hex_c8.hex_bb.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedBessel
import Definitions.hex_10.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_BesselDatum
import Definitions.hex_cc.hex_90.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BesselPeriodPositionOneEqZero
import Definitions.hex_0c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemberDatumOfFlagTie
import Theorems.hex_94.hex_ec.Thm_GlobalTheory_BesselCompare_co_surj
import Theorems.hex_9d.hex_c5.Thm_GlobalTheory_BesselCompare_subOne_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData
open scoped TensorProduct
open GlobalTheory GlobalTheory.BesselCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.BesselCompare
theorem _root_.solution (B : HSp D) {ρ : ℕ} (e : Fin ρ → B.V) : NFlag B (eMat B e) = Subgroup.closure (NS B e) := by
  unfold NFlag
  congr 1
  ext g
  refine and_congr (forall_congr' fun i => exists_congr fun a => and_congr Iff.rfl (subOne_iff B e g (e i) a)) ?_
  constructor
  · intro h x hx
    obtain ⟨a, ha⟩ := h (co B x) (by funext i; rw [cT_mulVec]; exact hx i)
    exact ⟨a, (subOne_iff B e g x a).1 ha⟩
  · intro h x hx
    obtain ⟨v, rfl⟩ := co_surj B x
    obtain ⟨a, ha⟩ := h v (fun i => by have := congrFun hx i; rwa [cT_mulVec] at this)
    exact ⟨a, (subOne_iff B e g v a).2 ha⟩
end GlobalTheory.BesselCompare
