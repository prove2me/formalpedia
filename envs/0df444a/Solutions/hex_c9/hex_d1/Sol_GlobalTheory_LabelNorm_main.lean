-- Prove2me | solution 1 for GlobalTheory.LabelNorm.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:36:14.500764+00:00
-- url     : https://prove2.me/submissions/580f7a49-53e7-4d9d-afde-b83c6e6ab4ff

import Mathlib
import Definitions.hex_6a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelsCharOne
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Definitions.hex_c1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFieldCharacterLabelsCompatNormPowInv
import Theorems.hex_3c.hex_65.Thm_GlobalTheory_LabelNorm_labels_norm_pow
import Theorems.hex_38.hex_7f.Thm_GlobalTheory_LabelNorm_labels_base
import Theorems.hex_0c.hex_42.Thm_GlobalTheory_LabelNorm_labels_inv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters GlobalTheory.ParamLabel
open GlobalTheory GlobalTheory.LabelNorm
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.LabelNorm
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (L : GlobalTheory.GLq.LabelDatum p) (N : ℕ), 0 < N → (∀ (d : ℕ) (h : d ∣ N) (θ : Tor p d →* ℂˣ) (x : Fbar p) (n : ℕ), LabelsChar L θ x → LabelsChar L ((θ.comp (torNorm p h)) ^ n) (x ^ n)) ∧ ∀ (χ : (ZMod p)ˣ →* ℂˣ) (a : (ZMod p)ˣ), LabelsTame L χ a → LabelsChar L (χ.comp (baseNorm p N)) (algebraMap (ZMod p) (Fbar p) (a : ZMod p)) ∧ LabelsTame L χ⁻¹ a⁻¹ :=
  fun _ _ L _ hN => ⟨labels_norm_pow L hN, fun χ a h => ⟨labels_base L hN χ a h, labels_inv L χ a h⟩⟩
end GlobalTheory.LabelNorm
