-- Prove2me | solution 1 for GlobalTheory.LatVac.latO_selfDual_approx_sign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:49:29.963798+00:00
-- url     : https://prove2.me/submissions/b57ebf95-c772-421b-a58e-86983a2b08c5

import Mathlib
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_ef.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharFinitePartRationalEqExpTraceStatement
import Definitions.hex_80.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMulStatement
import Definitions.hex_7b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsDualFamilySelfDualHermitianSpaceStatement
import Definitions.hex_a7.hex_08.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RationalHermitianRankOneLatticeSelfDualStatement
import Definitions.hex_cb.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ScaledMatrixMemRationalLatticeStatement
import Definitions.hex_6c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIntegralSplitIdempotentOverTwoStatement
import Definitions.hex_53.hex_26.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneEqSumPlaceIdempotentsOverTwoAddTwoMulStatement
import Definitions.hex_88.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ProdLeftEqMaps
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Theorems.hex_ad.hex_5c.Thm_GlobalTheory_LatVac_finPart_incA
import Theorems.hex_29.hex_54.Thm_GlobalTheory_LatVac_char_sympl_eq_one
import Theorems.hex_ec.hex_82.Thm_GlobalTheory_LatVac_approx
import Theorems.hex_65.hex_4c.Thm_GlobalTheory_LatVac_mem_of_char
import Theorems.hex_15.hex_f4.Thm_GlobalTheory_LatVac_le_of_two_of_half

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.LatVac
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LatVac
variable {D : D7}
variable {S T : HSp D}
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
namespace GlobalTheory.LatVac
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)), IsStdChar D ψ (-1) → IsSelfDualC S ΛS → IsSelfDualC T ΛT → (∀ u : WO S T, u.map (infPart D) = 0 → (u ∈ (latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True) ↔ ∀ u' ∈ (latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True), ψ (symplO S T u u') = 1)) ∧ (∀ γ : WO S T, γ.map (infPart D) = 0 → ∃ ρ ∈ ratL T S, ∃ u ∈ (latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True), (γ - ρ - u).map (finPart D) = 0) ∧ ∀ f : WO S T → ℂ, IsLatVac (heisO ψ S T) (latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True) f → ∀ u ∈ (latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True), ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ f' : WO S T → ℂ, IsLatVac (heisO ψ S T) (latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True) f' → heisO ψ S T u f' = ε • f' := by
  intro D ψ S T ΛS ΛT hψ hS hT
  refine ⟨fun u hu => ⟨fun h u' hu' => char_sympl_eq_one hψ hS hT h hu', mem_of_char hψ hS hT hu⟩,
    fun γ _ => ?_, fun _ _ u hu => ?_⟩
  · obtain ⟨M, u, hu, h⟩ := approx hS hT γ
    refine ⟨ratW T S M, ⟨M, rfl⟩, u, hu, ?_⟩
    ext i j
    change finPart D (γ i j - incA D (M i j) - u i j) = 0
    rw [RingHom.map_sub, RingHom.map_sub, h, finPart_incA, add_sub_cancel_left, sub_self]
  · obtain ⟨-, ε, hε, h⟩ := le_of_two_of_half
      (signGroup ψ _ (fun _ h _ h' => char_sympl_eq_one hψ hS hT h h')
        (IsLatVac (heisO ψ S T)
          (latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True)))
      (fun u hu => ⟨nsmul_mem hu 2, 1, one_mul _, fun f hf => by rw [hf.1 u hu, one_smul]⟩)
      (fun e he u hu hh => ⟨hu, 1, one_mul _, fun f hf => by rw [hf.2 e he u hu hh, one_smul]⟩) hu
    exact ⟨ε, mul_self_eq_one_iff.1 hε, h⟩
end GlobalTheory.LatVac
