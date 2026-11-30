-- Prove2me | solution 1 for PositivityTheory.PfBern.Assembly.range_ne_bot_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:08:30.737442+00:00
-- url     : https://prove2.me/submissions/fdbc7b6a-c495-47b4-a059-6378e8947bf2

import Mathlib
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_dd.hex_db.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_RightWhit
import Definitions.hex_d5.hex_b8.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_HighestDerivProd
import Definitions.hex_30.hex_be.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_TwKerLeComapOf
import Definitions.hex_d7.hex_f5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_Assembly
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.Assembly
variable {G : Type} [Group G] {X D A B Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup D] [Module ℂ D]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup Z] [Module ℂ Z]
variable [TopologicalSpace G]
omit [TopologicalSpace G]
namespace PositivityTheory.PfBern.Assembly
theorem _root_.solution (DS : A →ₗ[ℂ] D) (DT : B →ₗ[ℂ] D) (Dp : D →ₗ[ℂ] B) (hinj : Function.Injective DS)
    [Nontrivial A] [Nontrivial B] (h0 : ∀ a, Dp (DS a) = 0) (h1 : ∀ b, Dp (DT b) = b) :
    LinearMap.range DS ≠ ⊥ ∧ LinearMap.range DS ≠ ⊤ := by
  refine ⟨?_, ?_⟩
  · intro h
    obtain ⟨a, ha⟩ := exists_ne (0 : A)
    have hm : DS a ∈ LinearMap.range DS := LinearMap.mem_range_self DS a
    rw [h, Submodule.mem_bot] at hm
    exact ha (hinj (hm.trans DS.map_zero.symm))
  · intro h
    obtain ⟨b, hb⟩ := exists_ne (0 : B)
    have hm : DT b ∈ LinearMap.range DS := h ▸ Submodule.mem_top
    obtain ⟨a, ha⟩ := hm
    apply hb
    rw [← h1 b, ← ha, h0]
end PositivityTheory.PfBern.Assembly
