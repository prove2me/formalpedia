-- Prove2me | solution 1 for GlobalTheory.ParamLabel.Congr.eq_of_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:35:48.099778+00:00
-- url     : https://prove2.me/submissions/e4e52af2-b62f-4b24-ab9a-8a23dd521713

import Mathlib
import Definitions.hex_6a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelsCharOne
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Definitions.hex_0e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelledCharactersEqAndCongrPrimeToPart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters GlobalTheory.ParamLabel
open GlobalTheory GlobalTheory.ParamLabel GlobalTheory.ParamLabel.Congr
namespace GlobalTheory.ParamLabel.Congr
theorem _root_.solution {G : Type} [Monoid G] {M k : ℕ} (hM : M ≠ 0) (hk : k.Coprime M) {y z : G}
    (hy : y ^ M = 1) (hz : z ^ M = 1) (h : y ^ k = z ^ k) : y = z := by
  haveI : NeZero M := ⟨hM⟩
  set u := ((k : ZMod M)⁻¹).val with hu
  have hmod : k * u ≡ 1 [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, hu, ZMod.natCast_zmod_val, Nat.cast_one]
    exact ZMod.coe_mul_inv_eq_one _ hk
  have h1 := pow_eq_pow_of_modEq hmod hy
  have h2 := pow_eq_pow_of_modEq hmod hz
  rw [pow_one, pow_mul] at h1 h2
  rw [← h1, h, h2]
end GlobalTheory.ParamLabel.Congr
