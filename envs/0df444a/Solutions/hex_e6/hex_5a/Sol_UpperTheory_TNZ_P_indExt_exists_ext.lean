-- Prove2me | solution 1 for UpperTheory.TNZ.P_indExt.exists_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:56:57.369362+00:00
-- url     : https://prove2.me/submissions/fd716ad3-eef6-49ed-b944-d63f2f62f830

import Definitions.hex_8c.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_TensorProductVectors
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_cb.hex_77.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PIndExt
import Theorems.hex_4d.hex_dc.Thm_UpperTheory_TNZ_P_indExt_isOpen_KC
import Theorems.hex_fd.hex_ab.Thm_UpperTheory_TNZ_P_indExt_one_mem_KC
import Theorems.hex_a0.hex_f2.Thm_UpperTheory_TNZ_P_indExt_extFun_mul
import Theorems.hex_c7.hex_59.Thm_UpperTheory_TNZ_P_indExt_extFun_mem
import Theorems.hex_f4.hex_90.Thm_GlobalTheory_SmGL_MultiIrr_exists_parab_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open scoped TensorProduct Pointwise
open UpperTheory UpperTheory.TNZ
open UpperTheory.TNZ.P_indExt
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n) {X : Fin G.s → Type} [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)]
  (σ : ∀ a, Representation ℂ (GL (Fin (G.d a)) k) (X a))
variable {G σ}
namespace UpperTheory.TNZ.P_indExt
theorem _root_.solution (hL : LeviSubgroupRestriction) (hP : ParabolicInductionKernel) {φ : ↥(KO k (Fin n)) → ℂ} (hφ : φ ∈ G.V0sp)
    {v : ⨂[ℂ] a, X a}
    (hv : ∀ m : Levi k (fun a => Fin (G.d a)), (∀ a, m a ∈ KO k (Fin (G.d a))) →
      piTensor σ m v = (∏ a, ((G.μ a (GeneralLinearGroup.det (m a)) : ℂˣ) : ℂ)) • v) :
    ∃ F : IndSp G.e (piTensor σ), ∀ κ : ↥(KO k (Fin n)), F.1.1 κ = φ κ • v := by
  have hφ' := hφ
  obtain ⟨-, hφ2⟩ := hφ'
  refine ⟨⟨⟨extFun G σ φ v, extFun_mem hL hP hφ hv⟩, ?_⟩, fun κ => ?_⟩
  · refine mem_smoothPart_of_nhds (Filter.mem_of_superset ((isOpen_KC n G.lev).mem_nhds (one_mem_KC n G.lev))
      fun u hu => ?_)
    refine Subtype.ext (funext fun x => ?_)
    show extFun G σ φ v (x * u) = extFun G σ φ v x
    obtain ⟨p, w, hw, rfl⟩ := MultiIrr.exists_parab_mul G.e x
    have h2 : φ ⟨w * u, mul_mem hw hu.1⟩ = φ ⟨w, hw⟩ := hφ2 ⟨w, hw⟩ ⟨u, hu.1⟩ hu
    rw [mul_assoc, extFun_mul hL hP hφ hv p (w * u) (mul_mem hw hu.1), h2, extFun_mul hL hP hφ hv p w hw]
  · have h := extFun_mul hL hP hφ hv 1 κ κ.2
    rw [Subgroup.coe_one, one_mul] at h
    show extFun G σ φ v κ = _
    rw [h, map_one, map_one, map_one, Units.val_one, one_smul, Module.End.one_apply]
end UpperTheory.TNZ.P_indExt
