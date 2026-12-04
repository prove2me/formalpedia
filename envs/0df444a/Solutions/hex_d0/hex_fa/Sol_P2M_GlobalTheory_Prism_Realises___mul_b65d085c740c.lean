-- Prove2me | solution 1 for P2M_GlobalTheory_Prism_Realises___mul_b65d085c740c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:59:59.653319+00:00
-- url     : https://prove2.me/submissions/66dacc16-a5bb-4619-b666-44a0cfa99f2f

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_7a.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InvertibleSpanSingleton
import Definitions.hex_15.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NilpotentOfNotIsUnit
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Theorems.hex_73.hex_9f.Thm_GlobalTheory_Prism_IsAinf_galHom_mul
import Theorems.hex_af.hex_b9.Thm_GlobalTheory_Prism_Realises_j_act_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.Prism
variable {l : ℕ} [hl : Fact l.Prime]
open GlobalTheory.Prism.Realises
variable {K : FinExt l} {E : FCrys l ↥(OL K)} {P : Obj l ↥(OL K)} {e : P.A ≃+* Ainf l}
  {T : Type} [AddCommGroup T] [Module ℤ_[l] T] {ρ ρ' : ↥(GK K) → (T →ₗ[ℤ_[l]] T)}
  {j : E.M P →ₛₗ[(inclW l).comp e.toRingHom] (WCb l ⊗[ℤ_[l]] T)}
namespace GlobalTheory.Prism.Realises
theorem _root_.solution (H : Realises K E P e T ρ j) (g h : ↥(GK K)) : ρ (g * h) = ρ g ∘ₗ ρ h :=
  end_ext H.bc (galW l ((g * h : ↥(GK K)) : GQ l)) fun x => by
    have h1 := H.j_act_of (g * h) ((H.ainf.galHom g).comp (H.ainf.galHom h))
      (fun a => by rw [← H.ainf.galHom_mul, H.ainf.e_galHom]) x
    rw [← h1, E.tr_comp, H.j_act, H.j_act, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      Subgroup.coe_mul, map_mul]
    rfl
end GlobalTheory.Prism.Realises
