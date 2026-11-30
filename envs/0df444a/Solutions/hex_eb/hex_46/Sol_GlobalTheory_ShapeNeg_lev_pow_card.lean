-- Prove2me | solution 1 for GlobalTheory.ShapeNeg.lev_pow_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:31:34.692119+00:00
-- url     : https://prove2.me/submissions/8ac5a04a-d1ab-43a4-8098-ff9d0250fda2

import Mathlib
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
import Definitions.hex_a5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteCardTorsionLevelFractionRingQuot
import Theorems.hex_d2.hex_ef.Thm_GlobalTheory_ShapeNeg_natCard_lev_KO
import Theorems.hex_62.hex_4d.Thm_GlobalTheory_ShapeNeg_natCard_quot_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal
noncomputable section
open GlobalTheory GlobalTheory.ShapeNeg
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace GlobalTheory.ShapeNeg
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) {M : Type} [AddCommGroup M] [Module O M]
    (e : M ≃ₗ[O] Formalism.NG.KO O) (n : ℕ) [Finite (IsLocalRing.ResidueField O)] :
    Finite (Lev M (ϖ ^ n)) ∧
      Nat.card (Lev M (ϖ ^ n)) = Nat.card (IsLocalRing.ResidueField O) ^ n := by
  have hc : Nat.card (Lev M (ϖ ^ n)) = Nat.card (IsLocalRing.ResidueField O) ^ n := by
    rw [Nat.card_congr (levCongr e (ϖ ^ n)), natCard_lev_KO hϖ.ne_zero, natCard_quot_pow hϖ]
  refine ⟨Nat.finite_of_card_ne_zero ?_, hc⟩
  rw [hc]
  exact pow_ne_zero _ Nat.card_pos.ne'
end GlobalTheory.ShapeNeg
