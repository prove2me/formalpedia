-- Prove2me | Theorems.hex_46.hex_1d.Thm_GlobalTheory_HeckeLOneBound_norm_heckeL_one_le
-- name    : GlobalTheory.HeckeLOneBound.norm_heckeL_one_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:38:14.074845+00:00
-- url     : https://prove2.me/theorems/461dd511-569b-5b3b-a9c7-503c95a58462
-- title:
--   Hecke LOne Bound: norm hecke L one le
-- statement:
--   The Hecke LOne Bound construction uses the norm hecke L one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormCompletedHeckeLCMOneLePhragmenLindelof.lean#L99-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormCompletedHeckeLCMOneLePhragmenLindelof.lean#L99-L179

import Mathlib
import Definitions.hex_aa.hex_3c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeFunctionalEquationAbs_56207734e1ed91e8
import Definitions.hex_2d.hex_8c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CompletedLStripBounds
import Definitions.hex_8a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormHeckeLFunctionLeZetaThreeHalvesPowStatement
import Definitions.hex_06.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimitiveHeckeLFunctionInvOfTrivialOnMaxRealStatement
import Definitions.hex_42.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareBottomHalfRankDiffLeHalfRank
import Definitions.hex_b0.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_LGrowthGamma
import Definitions.hex_51.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormCompletedHeckeLCMOneLePhragmenLindelof
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal
noncomputable section
open GlobalTheory GlobalTheory.HeckeLOneBound
open GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds

theorem GlobalTheory.HeckeLOneBound.norm_heckeL_one_le : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (I : Type) [Fintype I] (φ : I → E →+* ℂ),
    GlobalTheory.Published.HeckeFunctionalEquationAbs → GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds.CompletedLBoundedInStrips → IsCMType φ →
    ∀ (χ : HChar E) (m : I → ℤ) (a : HeightOneSpectrum (𝓞 E) →₀ ℕ) (Λ : ℂ → ℂ),
    IsUnitary χ → TrivOnF χ → HasInf χ φ m → (∀ i, 0 < m i) → (∀ v, ExpAt χ v (a v)) → IsHeckeL χ Λ →
    ‖Λ 1‖ ≤ ‖riemannZeta (3 / 2)‖ ^ Module.finrank ℚ E *
      ((((discr E).natAbs * a.prod fun v k => Ideal.absNorm v.asIdeal ^ k : ℕ) : ℝ)) * ∏ i, (1 + (m i : ℝ)) := by sorry
