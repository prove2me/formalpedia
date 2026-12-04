-- Prove2me | solution 1 for GlobalTheory.RowIndex.ker_of_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:30:51.699787+00:00
-- url     : https://prove2.me/submissions/51f30b2b-3e18-4821-a410-26e50aae12de

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_03.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntAfApproxInterUnitConj
import Definitions.hex_f8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeSelfDualHermitian
import Definitions.hex_16.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtIdMulSupNatCastConj
import Definitions.hex_20.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsProdLeOfIsRadical
import Definitions.hex_2a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLatticeQuotPrime
import Definitions.hex_10.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPrimeIdempotentIntegralAdeles
import Definitions.hex_e8.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulVecMemConjSmulOfAdjoint
import Definitions.hex_85.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsChoiceOfIdem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S GlobalTheory.RowLev GlobalTheory.RowLev.Inhab NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.RowIndex
variable {I : AutInst}
namespace GlobalTheory.RowIndex
theorem _root_.solution {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {p N : ℕ} (hp : p ≠ 0)
    (r : R →+* ZMod p) (c : M →ₛₗ[r] (Fin N → ZMod p)) (hs : Function.Surjective c)
    (hc : Nat.card (M ⧸ (RingHom.ker r • (⊤ : Submodule R M))) = p ^ N) (y : M) :
    c y = 0 ↔ y ∈ RingHom.ker r • (⊤ : Submodule R M) := by
  set S : Submodule R M := RingHom.ker r • (⊤ : Submodule R M) with hS
  have hle : S ≤ LinearMap.ker c := fun y h => by
    refine Submodule.smul_induction_on h (fun a ha x _ => ?_) (fun x y hx hy => add_mem hx hy)
    rw [LinearMap.mem_ker, map_smulₛₗ, RingHom.mem_ker.1 ha, zero_smul]
  refine ⟨fun h => ?_, fun h => hle h⟩
  haveI : NeZero p := ⟨hp⟩
  haveI : Finite (M ⧸ S) := Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ hp)
  have hb : Function.Bijective (S.liftQ c hle) := by
    rw [Nat.bijective_iff_surjective_and_card]
    refine ⟨fun t => ?_, by rw [hc, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]⟩
    obtain ⟨y, rfl⟩ := hs t
    exact ⟨S.mkQ y, rfl⟩
  rw [← Submodule.Quotient.mk_eq_zero]
  apply hb.1
  rw [map_zero]
  exact h
end GlobalTheory.RowIndex
