-- Prove2me | Theorems.hex_2c.hex_32.Thm_ReciprocityTheory_ChartRestriction_DS_cns_toSum_core
-- name    : ReciprocityTheory.ChartRestriction.DS.cns_toSum_core
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T17:08:33.283167+00:00
-- url     : https://prove2.me/theorems/2c32c62c-549b-5c93-ab56-90bbd719f635
-- title:
--   DS: cns to Sum core
-- statement:
--   The DS construction uses the cns to Sum core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/ConsumerB.lean#L70-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/ConsumerB.lean#L70-L114

import Definitions.hex_c6.hex_b8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_ConsumerA
import Definitions.hex_57.hex_39.Def_Formalism_PeriodIntegrals_ZuckTensor
import Definitions.hex_a5.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_ConsumerB
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
open MeasureTheory

theorem ReciprocityTheory.ChartRestriction.DS.cns_toSum_core (dual : Bool) {ε : Fin n → Bool} {μ : Fin n → ℝ} (hμ : S7.IsHCParam μ)
    {T : S7.KType ε (lowK ε μ)} {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)} (hok : cns_Ok ε μ T Ψ)
    (lamS : Fin n → Fin n → ℝ) (Ts : ∀ s, S7.KType ε (lowK ε (lamS s)))
    (Ψs : ∀ s, Matrix (Fin n) (Fin n) ℂ → ((Ts s).V →L[ℂ] (Ts s).V))
    (hS : ∀ s, cns_Ok ε (lamS s) (Ts s) (Ψs s))
    (hsh : ∀ s, S7.IsHCParam (shiftF dual μ s) → lamS s = shiftF dual μ s)
    {η f : Fin n → smD ε (rreg ε)} (hη : η ∈ tensSub (genSub (smE ε (rreg ε)) (datumV ε Ψ T.w)))
    (hf : f ∈ tensSub (genSub (smE ε (rreg ε)) (datumV ε Ψ T.w))) :
    ∃ (ι : Type) (_ : Fintype ι) (sI : ι → Fin n) (vI wI : ∀ i, Hlam ε (Ψs (sI i)) (Ts (sI i)).w),
      (∀ i, S7.IsHCParam (shiftF dual μ (sI i)) ∧
        PI.UpqRep.IsKFin ε (sigLam ε (Ψs (sI i)) (Ts (sI i)).w) (vI i) ∧
        PI.UpqRep.IsKFin ε (sigLam ε (Ψs (sI i)) (Ts (sI i)).w) (wI i)) ∧
      ∀ g ∈ UJset ε, ∑ c, inner ℂ ((η c : smD ε (rreg ε)) : L2 ε)
          (tensGrp dual (rreg ε) g (fun d => ((f d : smD ε (rreg ε)) : L2 ε)) c) =
        ∑ i, inner ℂ (wI i) (sigLam ε (Ψs (sI i)) (Ts (sI i)).w g (vI i)) := by sorry
