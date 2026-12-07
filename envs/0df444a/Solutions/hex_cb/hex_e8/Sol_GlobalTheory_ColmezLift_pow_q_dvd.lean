-- Prove2me | solution 1 for GlobalTheory.ColmezLift.pow_q_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:00:13.219746+00:00
-- url     : https://prove2.me/submissions/55b67cbd-ff98-47cc-95e2-3f4f1bfa3c3a

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_63.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusLiftLubinTate
import Theorems.hex_cc.hex_a4.Thm_GlobalTheory_Decompl_Near_pow_mul
import Theorems.hex_f5.hex_bb.Thm_GlobalTheory_LTTilt_pow_sub_mem
import Theorems.hex_9b.hex_dd.Thm_GlobalTheory_UnramValue_pow_sub_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.BKReal GlobalTheory.Prism Formalism.BasicNotions.Examples₂.LB GlobalTheory.MemLoc GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.DiscEval GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.ColmezLift
variable {A : Type} [CommRing A]
namespace GlobalTheory.ColmezLift
theorem _root_.solution {l : ℕ} [Fact l.Prime] {p : A} (hl : (l : A) ∈ Ideal.span {p}) {f : ℕ} (hf : 1 ≤ f)
    {a b : A} {n : ℕ} (h : p ^ (n + 1) ∣ a - b) : p ^ (n + 1 + 1) ∣ a ^ l ^ f - b ^ l ^ f := by
  have h1 : a ^ l - b ^ l ∈ Ideal.span {p} ^ (n + 1 + 1) :=
    GlobalTheory.LTTilt.pow_l_sub_mem _ hl (by omega) (by rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact h)
  have h2 := GlobalTheory.LTTilt.pow_sub_mem _ h1 (l ^ (f - 1))
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← pow_mul, ← pow_mul, ← pow_succ'] at h2
  rwa [show f - 1 + 1 = f by omega] at h2
end GlobalTheory.ColmezLift
