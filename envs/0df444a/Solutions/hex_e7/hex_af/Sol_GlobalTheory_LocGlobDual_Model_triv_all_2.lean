-- Prove2me | solution 2 for GlobalTheory.LocGlobDual.Model.triv_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:24.309644+00:00
-- url     : https://prove2.me/submissions/5fe543c9-5912-4494-85df-385375a87b57

import Mathlib
import Definitions.hex_60.hex_24.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__CaraianiLocalGlobalDual_a8c68f830737d6c3
import Definitions.hex_d8.hex_d9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GelfandKazhdanDual_95b1c2ca7179b087
import Definitions.hex_ee.hex_f8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__NotCompatCyc_f43d8d53c697238b
import Definitions.hex_a3.hex_59.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolarizedPairLineIff
import Definitions.hex_79.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DualIsConjOfIsCsd_cc7e0bf2c57fe70a
import Theorems.hex_4b.hex_41.Thm_GlobalTheory_ContraPair_Model_polarizedPair_triv
import Theorems.hex_52.hex_38.Thm_GlobalTheory_ContraPair_dualIsConjBy_one
import Theorems.hex_31.hex_06.Thm_GlobalTheory_DRFil_Adapted_dual
import Theorems.hex_72.hex_75.Thm_GlobalTheory_GKCoh_isCohFor_triv
import Theorems.hex_bb.hex_dd.Thm_GlobalTheory_GalOfCusp_compNorm_quadChar
import Theorems.hex_15.hex_bc.Thm_GlobalTheory_LocGlobAll_Model_compat_triv
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.LocGlobAll.Model
open GlobalTheory GlobalTheory.LocGlobDual GlobalTheory.LocGlobDual.Model
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {a : ℕ}
variable (Ω : Type) [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω] {l : ℕ} [Fact l.Prime] (ι : Qbar l ≃+* ℂ)
namespace GlobalTheory.LocGlobDual.Model
theorem _root_.solution : DualIsConj (CuspSub.triv L (le_refl 1)) ∧ GKCoh.IsCohomological (CuspSub.triv L (le_refl 1)) ∧
    Compat Ω ι (CuspSub.triv L (le_refl 1)) 1 := by
  refine ⟨?_, ⟨_, GKCoh.isCohFor_triv le_rfl⟩, compat_triv Ω ι⟩
  have h := GlobalTheory.ContraPair.Model.polarizedPair_triv (L := L).dual
  rwa [pow_one, GlobalTheory.GalOfCusp.compNorm_quadChar, dualIsConjBy_one] at h
end GlobalTheory.LocGlobDual.Model
