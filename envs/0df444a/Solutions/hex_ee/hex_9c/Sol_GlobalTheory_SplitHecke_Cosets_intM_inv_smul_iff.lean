-- Prove2me | solution 1 for GlobalTheory.SplitHecke.Cosets.intM_inv_smul_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:35:06.579929+00:00
-- url     : https://prove2.me/submissions/3e6e3eaa-d74c-406b-9402-4b3330d07c77

import Mathlib
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_9c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankReductionRangeAddCorank
import Definitions.hex_66.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLinearEquivMapEqOfFinrankEq
import Definitions.hex_a0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardCosetsEqSubspacesKernelResidue
import Theorems.hex_fa.hex_20.Thm_GlobalTheory_SplitHecke_Cosets_map_res_eq_zero_iff
import Theorems.hex_a5.hex_2c.Thm_GlobalTheory_SplitHecke_Cosets_map_inj
import Theorems.hex_62.hex_6f.Thm_P2M_GlobalTheory_SplitHecke_Cosets_map_smul__9f6647cee4b3
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_07.hex_bf.Thm_GlobalTheory_SplitHecke_intM_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.SplitHecke
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitHecke GlobalTheory.SplitHecke.Cosets
open IsLocalRing
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] {p : O}
namespace GlobalTheory.SplitHecke.Cosets
theorem _root_.solution (hp : Irreducible p) {m n : ℕ} (X : Matrix (Fin m) (Fin n) O) :
    IntM O ((algebraMap O K p)⁻¹ • X.map (algebraMap O K)) ↔ X.map (residue O) = 0 := by
  have h0 : algebraMap O K p ≠ 0 := by
    intro h
    exact hp.ne_zero (IsFractionRing.injective O K (by rw [h, map_zero]))
  rw [map_res_eq_zero_iff hp, intM_iff]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, map_inj (K := K) ?_⟩
    rw [map_smul', hC, smul_smul, mul_inv_cancel₀ h0, one_smul]
  · rintro ⟨C, rfl⟩
    refine ⟨C, ?_⟩
    rw [map_smul', smul_smul, inv_mul_cancel₀ h0, one_smul]
end GlobalTheory.SplitHecke.Cosets
