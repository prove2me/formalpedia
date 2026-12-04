-- Prove2me | solution 1 for GlobalTheory.FlagChange.chg_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:49:04.40598+00:00
-- url     : https://prove2.me/submissions/42b43261-bfcb-4e44-8611-7d4f6d29c6ce

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_cd.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupMUIndep
import Definitions.hex_50.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularChangeRationalFlagIffRationalUnipot
import Theorems.hex_75.hex_7d.Thm_GlobalTheory_FlagChange_fvec_castSucc
import Theorems.hex_95.hex_e7.Thm_GlobalTheory_FlagChange_e_mem_Xa
import Theorems.hex_2b.hex_98.Thm_Formalism_HermitianLatticeCounting_P_e_mem_Xa
import Theorems.hex_b5.hex_de.Thm_PI_FRS_e_mem_Xa
import Theorems.hex_60.hex_dc.Thm_PI_FRS_fvec_castSucc
import Theorems.hex_81.hex_88.Thm_PI_ScalarPairDr_W_fvec_castSucc
import Theorems.hex_23.hex_86.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_fvec_castSucc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FlagChange
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
namespace GlobalTheory.FlagChange
theorem _root_.solution (F : FlagG S r T) {A : Matrix (Fin (r + 1)) (Fin (r + 1)) E} (hA : Uni A)
    {g : Fin (r + 1) → S.V} (hg : Chg F.fvec A g) (b : Fin (r + 1)) : g b - F.fvec b ∈ F.Xa b.1 := by
  have e : g b - F.fvec b = ∑ a ∈ Finset.univ.erase b, A a b • F.fvec a := by
    rw [hg b, ← Finset.add_sum_erase _ _ (Finset.mem_univ b), hA.2 b, one_smul, add_sub_cancel_left]
  rw [e]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hab : a ≠ b := Finset.ne_of_mem_erase ha
  rcases lt_or_gt_of_ne hab with h | h
  · have hlt : a.1 < b.1 := h
    have hr : a.1 < r := by have := b.2; omega
    have ea : a = (⟨a.1, hr⟩ : Fin r).castSucc := by ext; rfl
    rw [ea, fvec_castSucc]
    exact Submodule.smul_mem _ _ (e_mem_Xa F _ hlt)
  · rw [hA.1 a b h, zero_smul]
    exact Submodule.zero_mem _
end GlobalTheory.FlagChange
