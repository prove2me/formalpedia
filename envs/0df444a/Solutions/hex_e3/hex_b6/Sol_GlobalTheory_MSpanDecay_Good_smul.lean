-- Prove2me | solution 1 for GlobalTheory.MSpanDecay.Good.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:33:55.777687+00:00
-- url     : https://prove2.me/submissions/e954ec62-a640-4590-8fb6-85af8911c3a1

import Mathlib
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysOfMemSmoothSpan
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_fd.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WordAppendSingle
import Theorems.hex_f5.hex_c5.Thm_GlobalTheory_MSpanDecay_Growth_smul
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_5a.hex_08.Thm_GlobalTheory_AdelicU_IsRestrictedProd_smul
import Theorems.hex_2e.hex_18.Thm_GlobalTheory_Eis_CosetConv_smul
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_Grow_IsQuotIntL1_smul
import Theorems.hex_af.hex_f2.Thm_GlobalTheory_Grow_RapidDec_smul
import Theorems.hex_45.hex_5b.Thm_GlobalTheory_HCParam_Transposable_smul
import Theorems.hex_a6.hex_80.Thm_GlobalTheory_LeviHC_IsLineOf_smul
import Theorems.hex_c4.hex_fc.Thm_GlobalTheory_OneRep_Repr_smul
import Theorems.hex_60.hex_67.Thm_GlobalTheory_OpTrace_IsHilbertSchmidt_smul
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_OpTrace_IsTraceClass_smul
import Theorems.hex_68.hex_12.Thm_GlobalTheory_Orb_HasOrbInt_smul
import Theorems.hex_0a.hex_b7.Thm_GlobalTheory_Per_IsFact_smul
import Theorems.hex_7a.hex_50.Thm_GlobalTheory_RestrMeas_IsCylProd_smul
import Theorems.hex_6b.hex_8a.Thm_GlobalTheory_RestrMeas_IsHaarProd_smul
import Theorems.hex_6c.hex_16.Thm_GlobalTheory_ShortVecDecay_Decays_smul
import Theorems.hex_fa.hex_91.Thm_GlobalTheory_Size_RapidDecSm_smul
import Theorems.hex_54.hex_ed.Thm_GlobalTheory_UAut_IsCentral_smul
import Theorems.hex_2a.hex_17.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_smul
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.MSpanDecay
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.MSpanDecay
namespace Good
theorem _root_.solution {F : GA E a → ℂ} (hF : Good F) (z : ℂ) : Good (z • F) := by
  obtain ⟨hF1, hF2⟩ := hF
  refine ⟨Submodule.smul_mem _ z hF1, fun l => ?_⟩
  have e : (⟨z • F, Submodule.smul_mem _ z hF1⟩ : Sm E a) = z • ⟨F, hF1⟩ := rfl
  rw [e, map_smul, Submodule.coe_smul]
  exact ⟨(hF2 l).1.smul z, (hF2 l).2.smul z⟩
end Good
end GlobalTheory.MSpanDecay
