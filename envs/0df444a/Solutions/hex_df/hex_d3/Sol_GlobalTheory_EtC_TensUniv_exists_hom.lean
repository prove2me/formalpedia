-- Prove2me | solution 1 for GlobalTheory.EtC.TensUniv.exists_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:05:08.337171+00:00
-- url     : https://prove2.me/submissions/97cfa29b-9e71-4dac-993c-a8218bcc67b6

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlue
import Definitions.hex_dd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SheafComplexPairingTensorUniversalPropertyStatement
import Definitions.hex_96.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTensorUniversalProperty
import Theorems.hex_67.hex_2f.Thm_GlobalTheory_EtC_TensUniv_eq_of_lift
import Theorems.hex_da.hex_c1.Thm_GlobalTheory_T_sheafComplexPairing_tensor_universal_property


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.TensUniv
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC.TensUniv
theorem _root_.solution {I J K : Cx R} {τ : Pair I J K} (hτ : τ.IsTensor) (w : ℤ) (M : Shv R)
    (b : ∀ U : Scheme.{0}, Tens I J U w →ₗ[ULift.{1} R] Sec M U)
    (hb : ∀ (V U : Scheme.{0}) (g : V ⟶ U) x, Sec.res g (b U x) = b V (Tens.res g w x)) :
    ∃ m : K.X w ⟶ M, ∀ U x, Sec.map m (τ.lift U w x) = b U x := by
  obtain ⟨φ, hφn, hφl⟩ := GlobalTheory.T.sheafComplexPairing_tensor_universal_property R R τ hτ w M (fun U => (b U).toAddMonoidHom) hb
  have hsmul : ∀ U (r : ULift.{1} R) (y : Sec (K.X w) U), φ U (r • y) = r • φ U y := by
    intro U r
    refine eq_of_lift hτ (fun U y => φ U (r • y)) (fun U y => r • φ U y) ?_ ?_ ?_ U
    · intro V U g y
      rw [hφn]
      congr 1
      exact map_smul _ _ _
    · intro V U g y
      rw [← hφn]
      exact map_smul _ _ _
    · intro V x
      rw [← map_smul (τ.lift V w) r x, hφl, hφl]
      exact map_smul (b V) r x
  exact ⟨mkHom (fun U => { toFun := φ U, map_add' := map_add _, map_smul' := hsmul U }) hφn, fun U x => hφl U x⟩
end GlobalTheory.EtC.TensUniv
