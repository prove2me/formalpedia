-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.unr_wdOf_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:00:22.866487+00:00
-- url     : https://prove2.me/submissions/9910ded4-5e9d-4e73-9dd6-f7aee5dc8089

import Mathlib
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Theorems.hex_ba.hex_cb.Thm_GlobalTheory_WeilDeligne_exists_isMonodromy
import Theorems.hex_6b.hex_69.Thm_GlobalTheory_WeilDeligne_IsMonodromy_unr_wdOf_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module IsNilpotent
open GlobalTheory GlobalTheory.WeilDeligne
open MonodromyThm
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]
variable {r : G E Ω →* GL n (Qbar l)}
variable (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal) (ι : Qbar l ≃+* ℂ)
  (hr : Continuous fun g => (r g : Matrix n n (Qbar l)))
include hr
namespace GlobalTheory.WeilDeligne
theorem _root_.solution : (wdOf h hl ι r).unr ↔ ∀ σ ∈ Ine (F := E) A, r σ = 1 :=
  (exists_isMonodromy h hl (isTameChar_tameL h hl) hr).choose_spec.unr_wdOf_iff hl
    (isTameChar_tameL h hl) ι
end GlobalTheory.WeilDeligne
