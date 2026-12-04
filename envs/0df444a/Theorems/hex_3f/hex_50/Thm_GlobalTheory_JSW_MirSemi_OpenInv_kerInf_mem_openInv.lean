-- Prove2me | Theorems.hex_3f.hex_50.Thm_GlobalTheory_JSW_MirSemi_OpenInv_kerInf_mem_openInv
-- name    : GlobalTheory.JSW.MirSemi.OpenInv.kerInf_mem_openInv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:50:54.140704+00:00
-- url     : https://prove2.me/theorems/3f50416e-b257-592d-a82b-80b0ee3a69f1
-- title:
--   Open Inv: ker Inf mem open Inv
-- statement:
--   The Open Inv construction uses the ker Inf mem open Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanKernelSpanCuspFormRightInvariantOpen.lean#L68-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanKernelSpanCuspFormRightInvariantOpen.lean#L68-L74

import Mathlib
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerInfMemLocSpan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_30.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanKernelSpanCuspFormRightInvariantOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun Matrix MeasureTheory
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirSemi GlobalTheory.JSW.MirSemi.OpenInv
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.JSW.MirSemi.OpenInv.kerInf_mem_openInv {F : GA E a → ℂ} (hF : F ∈ openInv E a) {X : Type} [MeasurableSpace X]
    (ν : Measure X) (k : X → ℂ) (γ : X → GL (Fin a) (Cinf E)) : kerInf ν k γ F ∈ openInv E a := by sorry
