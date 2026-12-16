-- Prove2me | Theorems.hex_45.hex_f5.Thm_GlobalTheory_RealMult_TorsRankTwo_exists_charExp
-- name    : GlobalTheory.RealMult.TorsRankTwo.exists_charExp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:53:14.821132+00:00
-- url     : https://prove2.me/theorems/45f5f292-ea2d-5d00-9b66-231aefb66301
-- title:
--   Tors Rank Two: exists char Exp
-- statement:
--   The Tors Rank Two construction uses the exists char Exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionFreeRankTwo.lean#L34-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionFreeRankTwo.lean#L34-L55

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankTwoTorsion
import Definitions.hex_d5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClsDiagNatCastSmul
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmallCoprimeNorm
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianVarietyTorsionCardEqPowProof
import Definitions.hex_79.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFaithfullyFlatLevelOf
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFreeRankTwo
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RealMult
open GlobalTheory.RealMult.TorsRankTwo
open LevFlat

theorem GlobalTheory.RealMult.TorsRankTwo.exists_charExp (F : Type) [Field F] [NumberField F] (N : ℕ) (Ω : Type) [Field Ω] (hN : (N : Ω) ≠ 0) :
    ∃ q : ℕ, 1 ≤ q ∧ (∀ 𝔭 : Ideal (𝓞 F), 𝔭.IsMaximal → (N : 𝓞 F) ∈ 𝔭 → IsCoprime 𝔭 (Ideal.span {(q : 𝓞 F)})) ∧
      ∀ b : 𝓞 F, b ≠ 0 → IsCoprime (Algebra.norm ℤ b) (q : ℤ) → ((Algebra.norm ℤ b : ℤ) : Ω) ≠ 0 := by sorry
