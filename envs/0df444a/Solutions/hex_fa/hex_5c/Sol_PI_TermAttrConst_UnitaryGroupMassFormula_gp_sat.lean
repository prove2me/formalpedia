-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.gp_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:32:51.496127+00:00
-- url     : https://prove2.me/submissions/eab69fbc-6d22-4f0f-b84f-1a105f637133

import Mathlib
import Definitions.hex_1d.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpLocPSubE
import Definitions.hex_ba.hex_e5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpMfixLeU
import Theorems.hex_84.hex_e9.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_X_iso
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_90.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_mem_XLam
import Theorems.hex_8b.hex_6c.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_mem_localization_iff
import Theorems.hex_c3.hex_bc.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_z_mem_orth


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
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
  IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
  {Λ : Submodule (𝓞 E) S.V}
namespace PI.TermAttrConst.UnitaryGroupMassFormula
theorem _root_.solution (p : Ideal (𝓞 E)) [p.IsPrime] (F : LFlag S r T) (hl : IsLift Λ F)
    (hprim : ∀ c : E, c • F.fl.z ∈ Lsub Λ F → ∃ o : 𝓞 E, (o : E) = c) :
    ∀ w ∈ Formalism.HermitianLatticesTheory.localization₂ p Λ, w ∈ gpU F → w ∈ Formalism.HermitianLatticesTheory.localization₂ p (gpMfix Λ F) := by
  intro w hw hU
  obtain ⟨s, hs, hsw⟩ := (mem_localization_iff p Λ w).1 hw
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hU
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
  have hzΛ : F.fl.z ∈ Λ := hl.1
  have horth : s • (u + c • F.fl.z) ∈ orth S (Xsp F) := by
    rw [gp_osmul]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (gp_X_iso F u hu)
      (Submodule.smul_mem _ _ (z_mem_orth F)))
  have hLsub : (algebraMap (𝓞 E) E s * c) • F.fl.z ∈ Lsub Λ F := by
    unfold Lsub Lrep
    rw [Submodule.mem_inf]
    refine ⟨?_, ?_⟩
    · rw [Submodule.mem_sup]
      refine ⟨s • (u + c • F.fl.z), ?_, -((algebraMap (𝓞 E) E s) • u), ?_, ?_⟩
      · rw [Submodule.mem_inf]
        exact ⟨hsw, (Submodule.restrictScalars_mem _ _ _).2 horth⟩
      · rw [Submodule.restrictScalars_mem]
        exact Submodule.neg_mem _ (Submodule.smul_mem _ _ hu)
      · rw [gp_osmul, smul_add, smul_smul]
        abel
    · rw [Submodule.restrictScalars_mem]
      exact Submodule.smul_mem _ _ (z_mem_orth F)
  obtain ⟨o, ho⟩ := hprim _ hLsub
  have heq : s • (u + c • F.fl.z) = (algebraMap (𝓞 E) E s) • u + o • F.fl.z := by
    have : o • F.fl.z = (algebraMap (𝓞 E) E s * c) • F.fl.z := by
      rw [gp_osmul]
      exact congrArg (· • F.fl.z) ho
    rw [this, gp_osmul, smul_add, smul_smul]
  have hoz : o • F.fl.z ∈ Λ := Submodule.smul_mem _ o hzΛ
  have hsu : (algebraMap (𝓞 E) E s) • u ∈ XLam Λ F := by
    refine mem_XLam.2 ⟨?_, Submodule.smul_mem _ _ hu⟩
    have : (algebraMap (𝓞 E) E s) • u = s • (u + c • F.fl.z) - o • F.fl.z := by rw [heq]; abel
    rw [this]
    exact Submodule.sub_mem _ hsw hoz
  refine (mem_localization_iff p _ _).2 ⟨s, hs, ?_⟩
  rw [heq]
  refine Submodule.add_mem _ (Submodule.subset_span (Set.mem_union_left _ hsu)) ?_
  refine Submodule.smul_mem _ o (Submodule.subset_span (Set.mem_union_right _ ?_))
  rw [Set.mem_singleton_iff, hl.2]
end PI.TermAttrConst.UnitaryGroupMassFormula
