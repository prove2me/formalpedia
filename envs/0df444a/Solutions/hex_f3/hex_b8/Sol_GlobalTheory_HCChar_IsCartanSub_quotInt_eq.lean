-- Prove2me | solution 1 for GlobalTheory.HCChar.IsCartanSub.quotInt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:29:12.893685+00:00
-- url     : https://prove2.me/submissions/399f19a3-b53e-4bea-b6e3-dd34fb41781e

import Mathlib
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Theorems.hex_8f.hex_28.Thm_GlobalTheory_HCChar_IsCartanSub_eq_cent
import Theorems.hex_5d.hex_7d.Thm_GlobalTheory_HCChar_IsCartanSub_isMulRightInvariant
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_14.hex_3e.Thm_GlobalTheory_AdelicU_IsRestrictedProd_isMulRightInvariant
import Theorems.hex_47.hex_dc.Thm_GlobalTheory_RestrMeas_IsHaarProd_isMulRightInvariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Matrix Polynomial GlobalTheory.Orb GlobalTheory.OpTrace
open GlobalTheory.AutomorphicL2Unitary (descend LeftInv mk measurable_mk)
open Formalism.REAL (UJ KG muK Jm)
open Formalism.QuantumDeterminants (IsHCParam IsCRepOn)
open Formalism.MainNotions.S (IsURepOn IsIrredOn IsDS UJset)
open GlobalTheory.FlagMeas (IsIsoFlag flagM)
open GlobalTheory.RealInd (IsIrrAdm IsIndModel IndModule Flag groupRep indFun leviOne mats)
open scoped ENNReal NNReal Topology
noncomputable section
open GlobalTheory GlobalTheory.HCChar
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.HCChar
namespace IsCartanSub
theorem _root_.solution {T : Subgroup (UJ ε)} (h : IsCartanSub T) {t : UJ ε} (ht : t ∈ T)
    (hr : IsRegSS (ujMat ε t)) (dt : Measure T) [dt.IsHaarMeasure] {μ : Measure (UJ ε)} {f : UJ ε → ℂ} {c : ℂ}
    (hf : ∀ (ds : Measure (cent t)) [ds.IsHaarMeasure] [ds.IsMulRightInvariant], HasOrbInt μ t ds f c) :
    quotInt T dt μ (conjFn t f) = c := by
  have := h.isMulRightInvariant dt
  obtain rfl := h.eq_cent ht hr
  exact (hf dt).2
end IsCartanSub
end GlobalTheory.HCChar
