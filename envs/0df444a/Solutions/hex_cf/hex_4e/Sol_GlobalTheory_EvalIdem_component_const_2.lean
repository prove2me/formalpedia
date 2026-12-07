-- Prove2me | solution 2 for GlobalTheory.EvalIdem.component_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:16:14.179482+00:00
-- url     : https://prove2.me/submissions/b527d96f-1e52-4c19-b6f6-2d1fd8157acc

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_41.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodOfComplete
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIntegersTensorEqLetterwiseProductAinfStatement
import Definitions.hex_5b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsBisExtra
import Definitions.hex_68.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootOfUnityPrimeToTeichmullerLift
import Definitions.hex_9d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProductMapTensorAinfToBcrisWachInclusionConstant
import Theorems.hex_17.hex_71.Thm_GlobalTheory_EvalIdem_const_eq
import Theorems.hex_89.hex_9b.Thm_GlobalTheory_EvalIdem_component_algebraMap
import Theorems.hex_f3.hex_cc.Thm_GlobalTheory_EvalIdem_component_teich
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_91.hex_39.Thm_GlobalTheory_MemLoc_exists_isTiltOf
import Theorems.hex_83.hex_1c.Thm_GlobalTheory_T_unramifiedIntegers_tensor_eq_letterwise_product_Ainf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.EvalIdem
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} {LL : FinExt l}
set_option maxHeartbeats 800000
namespace GlobalTheory.EvalIdem
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ (K : FinExt l) (s : ℕ) (LL : FinExt l), Good K s LL → ∀ (Γ : GamS P K s LL) (R : WSer Γ) (I : IoS AI R), IoW I → ∀ β : RA LL →+* ↥LL.1 ⊗[ℚ_[l]] P.R.B, IsBeta AI β → ∀ (i : ZMod (Module.finrank ℚ_[l] ↥(K0 K))) (ι : ↥LL.1 →ₐ[ℚ_[l]] P.R.BdR), (∀ c : ↥(K0 K), ι (Γ.emb i c) = algebraMap ↥(K0 K) P.R.BdR c) → ∀ o : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → ↥(OL LL), Algebra.TensorProduct.productMap ι P.ιB (β (I.io (fun j => PowerSeries.C (o j)))) = ι (o i : ↥LL.1) := by
  intro l _ P AI T K s LL hG Γ R I hI β hβ i ι hι o
  obtain ⟨-, -, hu⟩ := GlobalTheory.T.unramifiedIntegers_tensor_eq_letterwise_product_Ainf l P K s LL hG Γ.emb Γ.emb_bij
  refine const_eq
    (fun a => ∃ (c : ↥(K0 K)) (m : ℕ), 0 < m ∧ ¬ l ∣ m ∧ (c : Om l) ^ m = 1 ∧
      ∀ j, ((a j : ↥(OL LL)) : ↥LL.1) = Γ.emb j c)
    (fun S _ _ f f' h => hu S f f' fun c m hm hl hc a ha => h a ⟨c, m, hm, hl, hc, ha⟩) I.io
    ((Algebra.TensorProduct.productMap ι P.ιB).toRingHom.comp β)
    (ι.toRingHom.comp (algebraMap ↥(OL LL) ↥LL.1)) i (component_algebraMap hβ ι) ?_ o
  rintro a ⟨c, m, hm, hl, hc, ha⟩
  obtain ⟨xb, hxb⟩ := GlobalTheory.MemLoc.exists_isTiltOf (c : Om l) m hm hl hc
  have h1 := component_teich hβ ι c m hm hl hc xb hxb
  rw [← hI c m hm hl hc xb hxb a ha, ← hι, ← ha] at h1
  exact h1
end GlobalTheory.EvalIdem
