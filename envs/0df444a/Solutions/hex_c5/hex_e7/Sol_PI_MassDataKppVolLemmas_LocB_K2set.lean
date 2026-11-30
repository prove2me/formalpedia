-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.LocB_K2set
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:02:49.368181+00:00
-- url     : https://prove2.me/submissions/5c0ec04b-7feb-412b-87d3-c79a69efbec1

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_c2.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocLocGLInvVal
import Definitions.hex_a7.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocBEOfNatCast
import Theorems.hex_b9.hex_58.Thm_PI_MassDataKppVolLemmas_LocB_fmat
import Theorems.hex_85.hex_e6.Thm_PI_MassDataKppVolLemmas_LocB_Kset
import Theorems.hex_62.hex_ca.Thm_PI_MassDataKppVolLemmas_LocB_InMod
import Theorems.hex_74.hex_3a.Thm_PI_MassDataKppVolLemmas_Loc_locM_sub_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open scoped TensorProduct Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField
open Formalism.MainNotions.S (AutInst)
open Formalism.L2.SG.HidaSetting
variable (I : AutInst)
namespace PI.MassDataKppVolLemmas
theorem _root_.solution {r k : ℕ} (g : ℕ) (e0 : Fin r → VA I) (z0 : VA I) (β : Fin k → VA I)
    (a : Af I.F) (ha : a * a = a) (hi : a ∈ Formalism.UG.intAd I.F) (x : I.Gf) (hx : x ∈ K2set I g e0 z0 β) :
    locG I a x ∈ K2set I g e0 z0 β := by
  have hx' : x ∈ I.Kset ∧ K2cong I g e0 z0 β x := hx
  obtain ⟨hK, h1, h2, h3⟩ := hx'
  have key : ∀ w : VA I, (I.fmat (locG I a x) - 1) *ᵥ w = eOf I a • ((I.fmat x - 1) *ᵥ w) := by
    intro w
    rw [LocB_fmat I a ha, Loc_locM_sub_one]
  refine And.intro (LocB_Kset I a ha hi x hK) (And.intro ?_ (And.intro ?_ ?_))
  · intro r'
    rw [key]
    exact LocB_InMod I _ _ a hi _ (h1 r')
  · rw [key]
    exact LocB_InMod I _ _ a hi _ h2
  · intro i
    rw [key]
    exact LocB_InMod I _ _ a hi _ (h3 i)
end PI.MassDataKppVolLemmas
