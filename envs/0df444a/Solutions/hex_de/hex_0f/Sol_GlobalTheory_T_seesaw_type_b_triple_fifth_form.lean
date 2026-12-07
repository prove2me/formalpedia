-- Prove2me | solution 1 for GlobalTheory.T.seesaw_type_b_triple_fifth_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:16:42.288949+00:00
-- url     : https://prove2.me/submissions/ec4f1b6c-8616-412e-85a7-63dda6a6e419

import Mathlib
import Definitions.hex_46.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBTripleFifthForm
import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
import Definitions.hex_c6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelEigenContinuous
import Definitions.hex_cb.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdQ
import Definitions.hex_06.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBTripleFifthFormStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_63.hex_8b.Thm_GlobalTheory_ShiftAdapted_shift_acts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.StdPairLoc
open scoped Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.measFv GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.borelFv
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} (B : Base F E) {a b : ℕ}
    (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W),
    IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ ι, G.M'.IsLinBar B.ψ B.τ₁ 1 1 ι → ∀ φ ∈ SB (Fin (b + 2) × Fin (a + (b + 2)) → Fv F B.v₁), ∀ l : (AE F E)ˣ, ∃ (c₀ : ℂ) (s x : Fv F B.v₁),
      ∀ (Y : Matrix (Fin b) (Fin (a + b)) (Fv F B.v₁)) (r : Fin (a + (b + 2)) → Fv F B.v₁) (c : Fin b → Fv F B.v₁),
        ι (schr (GlobalTheory.LatVac.psiAt B.ψ B.v₁) (GlobalTheory.LatVac.locCo G.M'.co B.v₁ (shiftB σ H H' l)) φ)
            (GlobalTheory.PlaneBasis.crdP B.τ₁ H * insS Y r c 0 * GlobalTheory.PlaneBasis.crdQ B.τ₁ H') =
          c₀ * GlobalTheory.LatVac.psiAt B.ψ B.v₁ (s * r ⟨a, by omega⟩) * ι φ (GlobalTheory.PlaneBasis.crdP B.τ₁ H * insS Y r c x * GlobalTheory.PlaneBasis.crdQ B.τ₁ H') := by
  first | exact @GlobalTheory.ShiftAdapted.shift_acts | exact GlobalTheory.ShiftAdapted.shift_acts | (intros; apply GlobalTheory.ShiftAdapted.shift_acts <;> assumption)
end _root_.GlobalTheory.T
