-- Prove2me | Theorems.hex_0a.hex_af.Thm_GlobalTheory_SUVolBound_sum_covolume_le
-- name    : GlobalTheory.SUVolBound.sum_covolume_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:10:21.827604+00:00
-- url     : https://prove2.me/theorems/0aafff04-5e6e-5098-9f31-b52b010468bf
-- title:
--   SUVol Bound: sum covolume le
-- statement:
--   The SUVol Bound construction uses the sum covolume le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealUnitaryCovolumeSum.lean#L89-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealUnitaryCovolumeSum.lean#L89-L143

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_7e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorProductBoundStatement
import Definitions.hex_58.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianLieVolumeFormulaStatement
import Definitions.hex_ed.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FormallyUnramifiedRingOfIntegersIffDifferentIdea
import Definitions.hex_a2.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FinrankEqTwoMulHalfDegree
import Definitions.hex_d3.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryLieBasisStatement
import Definitions.hex_02.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMultipleInLieLatticeStatement
import Definitions.hex_e9.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealUnitaryCovolumeSum
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SUVolBound

theorem GlobalTheory.SUVolBound.sum_covolume_le : GlobalTheory.Published.TamagawaSpecialUnitary → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (Λ : Submodule (𝓞 E) (Fin r → E)) (x : Frame X.Ψ r) [MeasurableSpace (realSU X.Ψ X.Gm)] [BorelSpace (realSU X.Ψ X.Gm)] (J : Type) (s : J → Matrix (Fin r) (Fin r) (RA (maximalRealSubfield E) E)), 2 ≤ r → Unr E → SelfDualLat X.Gm Λ → IsOrth X x → IsSReps X.Gm (Λ : Set (Fin r → E)) 1 s → ∑' j, covolume (inReal X.Ψ X.Gm (ratStab X.Gm (Λ : Set (Fin r → E)) (s j))) (realSU X.Ψ X.Gm) (riemHaar X.Ψ X.Gm x) ≤ ENNReal.ofReal (rdE E ^ ((fdeg E : ℝ) * ((r : ℝ) ^ 2 - 1) / 2) * (Real.sqrt r * ∏ i ∈ Finset.Icc 2 r, ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ i) ^ fdeg E) := by sorry
