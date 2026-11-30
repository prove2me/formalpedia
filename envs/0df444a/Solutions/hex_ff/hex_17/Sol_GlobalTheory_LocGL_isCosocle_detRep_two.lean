-- Prove2me | solution 1 for GlobalTheory.LocGL.isCosocle_detRep_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:21:04.725239+00:00
-- url     : https://prove2.me/submissions/844934e6-0547-46b8-9294-75c05b0c8d1f

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_33.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionContragredient
import Definitions.hex_0a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqSumBallFn
import Definitions.hex_83.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BallFnSubMemOfRadial
import Definitions.hex_ca.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BallFnMemAndOneMemOfSubMem
import Definitions.hex_01.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivContraOfChar
import Theorems.hex_20.hex_ea.Thm_GlobalTheory_LocGL_ProjLine_nonempty_equiv_contra_ofChar
import Theorems.hex_8a.hex_bf.Thm_GlobalTheory_LocGL_ProjLine_isCosocle_of_contra
import Theorems.hex_98.hex_1c.Thm_GlobalTheory_LocGL_ProjLine_exists_line
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_7d.hex_a2.Thm_GlobalTheory_SmGL_IndDual_inductionContragredient
import Theorems.hex_0e.hex_6c.Thm_GlobalTheory_SmGL_InductionContragredient_nonempty_equiv
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_dd.hex_92.Thm_GlobalTheory_SmGL_continuous_leviEmb
import Theorems.hex_0e.hex_7a.Thm_GlobalTheory_SmGL_exists_open_normalised_subgroup_subset
import Theorems.hex_d4.hex_f7.Thm_GlobalTheory_SmGL_isIrreducible_ofChar
import Theorems.hex_d8.hex_a8.Thm_GlobalTheory_SmGL_isSmoothChar_deltaHalf
import Theorems.hex_be.hex_b3.Thm_GlobalTheory_SmGL_isSmooth_ofChar_iff
import Theorems.hex_d4.hex_88.Thm_GlobalTheory_SmGL_isSmooth_parInd
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix Topology
open scoped OnePoint
open GlobalTheory GlobalTheory.LocGL
open ProjLine
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {χ : kˣ →* ℂˣ}
namespace GlobalTheory.LocGL
theorem _root_.solution {η : kˣ →* ℂˣ} (hη : IsSmoothChar η) :
    IsCosocle (detRep (Fin 2) η) (parInd pts (ofChar (detLevi pts η⁻¹)⁻¹)) := by
  have hΘ : IsSmoothChar (detLevi pts η⁻¹)⁻¹ :=
    ((hη.inv.detChar.comp _ (continuous_leviEmb k pts)).mul (isSmoothChar_deltaHalf k).inv).inv
  obtain ⟨V, _, _, π, f, ⟨φ⟩, hf, -, h, -⟩ := exists_line hη.inv
  obtain ⟨a⟩ := nonempty_equiv_contra_ofChar hΘ
  rw [inv_inv] at a
  obtain ⟨b⟩ := (IndDual.inductionContragredient k).nonempty_equiv pts ((isSmooth_ofChar_iff _).2 hΘ)
  refine isCosocle_of_contra (fun U hU => ?_) (isSmooth_parInd _ _) ((φ.trans (parIndEquiv pts a)).trans b) f hf
    fun S hS => (h S).elim
      (fun e => ((isAtom_range (isIrreducible_ofChar _) f hf).le_iff.1 e).resolve_left hS ▸ le_rfl) fun e => e ▸ le_top
  obtain ⟨J, hJ, h1, h2, -⟩ := exists_open_normalised_subgroup_subset k (Fin 2) U hU
  exact ⟨J, hJ, SplitFlip.isCompact_KO.of_isClosed_subset (J.isClosed_of_isOpen hJ) h2, h1⟩
end GlobalTheory.LocGL
