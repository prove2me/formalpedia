-- Prove2me | solution 1 for GlobalTheory.Cusp.constTerm_eq_zero_of_mem_cuspCont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:47:17.324864+00:00
-- url     : https://prove2.me/submissions/51aca5d9-b95b-4aeb-a07d-73e4cd75c52e

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_93.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemExtSubSpanDepth
import Definitions.hex_6b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurePreservingConj
import Definitions.hex_c5.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConstantTermAlongFlagEqZeroOfCuspidal
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_7a.hex_a2.Thm_GlobalTheory_AutFunCompare_isCuspFun_iff
import Theorems.hex_93.hex_2e.Thm_GlobalTheory_Cusp_Cocompact_constTermOn_const
import Theorems.hex_6e.hex_8f.Thm_GlobalTheory_Cusp_IsoFlag_par_le_parab
import Theorems.hex_44.hex_65.Thm_GlobalTheory_Cusp_IsoFlag_par_single
import Theorems.hex_44.hex_d6.Thm_GlobalTheory_Cusp_IsoFlag_unip_le_par
import Theorems.hex_d3.hex_5c.Thm_GlobalTheory_Cusp_IsoFlag_unip_single_le
import Theorems.hex_26.hex_3c.Thm_GlobalTheory_Cusp_Stages_constTermOn_stages
import Theorems.hex_e8.hex_1f.Thm_GlobalTheory_Cusp_cocompact_flag
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.Mem.Th GlobalTheory.Cusp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Cusp
namespace GlobalTheory.Cusp
theorem _root_.solution (D : D7) (V : HSp D) (φ : GA D V → ℂ) (h : φ ∈ cuspCont V) (𝔉 : IsoFlag V)
    (h𝔉 : 𝔉.Proper) : constTerm 𝔉 φ = 0 := by
  have hi : (⟨1, Nat.succ_lt_succ h𝔉⟩ : Fin (𝔉.k + 1)) ≠ 0 := Fin.ne_of_val_ne one_ne_zero
  have h0 : constTermOn (GQ V) (NA (.single (𝔉.isIsotropic hi))) φ = 0 :=
    (isCuspFun_iff h.2.1).1 h.2.2 _ (𝔉.isIsotropic hi)
  funext x
  refine (Stages.constTermOn_stages (GA D V) (GQ V) (NA 𝔉) (NA (.single (𝔉.isIsotropic hi)))
    (𝔉.unip_single_le D.sp.cm _ hi) (fun p hp n hn => IsoFlag.conj_mem_unip ?_ hn) (cocompact_flag D V 𝔉)
    (cocompact_single _) φ h.2.1 h.1 x).trans ?_
  · rw [IsoFlag.par_single]
    exact 𝔉.par_le_parab D.sp.cm _ _ (𝔉.unip_le_par D.sp.cm _ hp)
  · rw [h0]
    exact (cocompact_flag D V 𝔉).constTermOn_const 0 x
end GlobalTheory.Cusp
