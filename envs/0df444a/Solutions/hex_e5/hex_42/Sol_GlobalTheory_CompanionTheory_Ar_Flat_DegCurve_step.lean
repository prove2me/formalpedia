-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:24:02.188159+00:00
-- url     : https://prove2.me/submissions/12c799a7-4632-491c-830f-ba338d29ebc0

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
import Theorems.hex_61.hex_9f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_hodge_part
import Theorems.hex_df.hex_87.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_conj_part
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_range_twist
import Theorems.hex_cd.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_Crv_SubFrob_subDeg_frob
import Theorems.hex_7d.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_Crv_deg_shortExact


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
theorem _root_.solution [CharP k p] (hk : ∀ i (c : k), C.v i (algebraMap k K c) ≤ 1)
    (x : TensorProduct ℤ k O) (hx : IsIdempotentElem x) :
    subDeg C D.H (LinearMap.range (act k D.ρH (frobT k O p x))) =
      p * subDeg C D.H (LinearMap.range (act k D.ρH x)) := by
  have hx' : IsIdempotentElem (frobT k O p x) := by
    unfold IsIdempotentElem; rw [← map_mul, hx.eq]
  rw [conj_part D k hk _ hx', range_twist k, range_twist k, hodge_part D k hk x hx,
    GlobalTheory.CompanionTheory.Ar.Crv.SubFrob.subDeg_frob K C p d _ _ D.lie_bun,
    GlobalTheory.CompanionTheory.Ar.Crv.SubFrob.subDeg_frob K C p d _ _
      (GlobalTheory.CompanionTheory.Ar.Crv.deg_shortExact K C _ _ _ _ _ _ _ _ D.H_bun D.hodge).1, mul_add, add_comm]
end GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
