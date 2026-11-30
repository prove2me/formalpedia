-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.conj_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:14:37.563135+00:00
-- url     : https://prove2.me/submissions/62ecee8f-8d6a-44d8-b6fd-03936c803778

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_55.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwistApply
import Definitions.hex_96.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactFirstTermBundle
import Definitions.hex_da.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LinearIndependentMapVec
import Definitions.hex_e6.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenProjectorsSplitAction
import Definitions.hex_30.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FilteredExactSequenceProjectorBundlesStatement
import Definitions.hex_90.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModuleBasisLatticeBundleFreeStatement
import Definitions.hex_40.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgebraActionBundleFiltrationStepStatement
import Definitions.hex_34.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealDescendingOneDimQuotientStatement
import Definitions.hex_53.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SplitHermitianGeneratorsExist
import Theorems.hex_81.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_act_isHom
import Theorems.hex_7f.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_act_comm
import Theorems.hex_e0.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_idem_apply
import Theorems.hex_f4.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_conjT_apply
import Theorems.hex_7f.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_toEnd_apply
import Theorems.hex_24.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_twist_apply
import Theorems.hex_a4.hex_50.Thm_GlobalTheory_T_filtered_exact_sequence_projector_bundles


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
open GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.SplitProj
variable {K : Type} [Field K] {C : ACurve K} {p : ℕ} [Fact p.Prime] [CharP K p] {O : Type}
  [CommRing O] [StarRing O] {d : ℕ} (D : ConjData C p O d) (k : Type) [Field k] [Algebra k K]
namespace GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
theorem _root_.solution (hk : ∀ i (c : k), C.v i (algebraMap k K c) ≤ 1) (x : TensorProduct ℤ k O)
    (hx : IsIdempotentElem x) :
    subDeg C D.H (LinearMap.range (act k D.ρH x)) =
      subDeg C (frobLat C p D.lie) (LinearMap.range (act k (toEnd (twist p D.ρ)) x)) +
      subDeg C (frobLat C p (dotDual C D.lie))
        (LinearMap.range (act k (toEnd (twist p (conjT D.ρ))) x)) := by
  refine GlobalTheory.T.filtered_exact_sequence_projector_bundles K C _ _ _ _ _ _ _ _ _ _ _ D.H_bun D.conj (idem_apply _ hx) (idem_apply _ hx)
    (idem_apply _ hx) (fun y => ?_) (fun y => ?_) (act_isHom C D.H_bun hk _ D.ρH_hom x)
  · refine (act_comm (toEnd (twist p D.ρ)) D.ρH D.α (fun a v => ?_) x y)
    rw [toEnd_apply, twist_apply, D.α_act]
  · refine (act_comm D.ρH (toEnd (twist p (conjT D.ρ))) D.β (fun a v => ?_) x y)
    rw [D.β_act, toEnd_apply, twist_apply, conjT_apply]
end GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
