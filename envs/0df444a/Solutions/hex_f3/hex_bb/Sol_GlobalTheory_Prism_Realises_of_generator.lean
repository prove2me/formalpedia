-- Prove2me | solution 1 for GlobalTheory.Prism.Realises.of_generator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:15:16.532792+00:00
-- url     : https://prove2.me/submissions/4b55a5e1-7b51-49f9-a388-8a6812a52e70

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_7a.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InvertibleSpanSingleton
import Definitions.hex_15.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NilpotentOfNotIsUnit
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Theorems.hex_c8.hex_a6.Thm_GlobalTheory_Prism_IsAinf_isUnit_inclW
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_Prism_exists_isFrac
import Theorems.hex_f5.hex_ea.Thm_GlobalTheory_Prism_FCrys_frac_agree
import Theorems.hex_bc.hex_ba.Thm_GlobalTheory_Prism_smul_eq_of_isUnit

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
theorem _root_.solution (H : IsAinf K P e) (bc : SemiBC j) (d₀ : ↥P.I) (hd : Ideal.span {(d₀ : P.A)} = P.I)
    (hφ : ∀ (x m : E.M P) (k : ℕ), IsFrac (d₀ : P.A) (E.Φ P d₀ x) m k →
      inclW l (e d₀) ^ k • TensorProduct.map (frobW l).toLinearMap LinearMap.id (j x) = j m)
    (hact : ∀ (g : ↥(GK K)) (x : E.M P),
      j (E.tr (H.galHom g) x) = TensorProduct.map (galW l (g : GQ l)).toLinearMap (ρ g) (j x)) :
    Realises K E P e T ρ j := by
  refine ⟨H, bc, fun d hd0 x m k h => ?_, hact⟩
  have : IsDomain P.A := e.toMulEquiv.isDomain
  have hu := H.isUnit_inclW hd
  have h0 : (d₀ : P.A) ≠ 0 := fun h0 => hu.ne_zero (by rw [h0, map_zero, map_zero])
  obtain ⟨n, i, hn⟩ := exists_isFrac (d₀ : P.A) (E.Φ P d₀ x)
  exact smul_eq_of_isUnit j hu (E.frac_agree P d d₀ hd0 h0 x m n k i h hn) (hφ x n i hn)
end GlobalTheory.Prism.Realises
