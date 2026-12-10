-- Prove2me | Theorems.hex_37.hex_a4.Thm_GlobalTheory_LevCusp_integral_zero_of_scaled
-- name    : GlobalTheory.LevCusp.integral_zero_of_scaled
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T08:43:24.727817+00:00
-- url     : https://prove2.me/theorems/37a484a0-fa98-5b34-92cb-073244adb701
-- title:
--   Lev Cusp: integral zero of scaled
-- statement:
--   The Lev Cusp construction uses the integral zero of scaled property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormIffLevelCoverPullback.lean#L25-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormIffLevelCoverPullback.lean#L25-L44

import Mathlib
import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_f4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverComplexModelsComponentsIsometriesDegreStatement
import Definitions.hex_45.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverPullbackReadingEqUnitConstPowMul
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_21.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MemCuspFormsOfMultipleRationalIsometryMove
import Definitions.hex_76.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaximumBoundField
import Definitions.hex_be.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanZeroCompSmulPeriodicFundamentalDomainStatement
import Definitions.hex_9e.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosNatSmulMemOfSpanningNumberFieldLatticeStatement
import Definitions.hex_3d.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormIffLevelCoverPullback
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.LevCusp
open GlobalTheory.Dict (castFr)
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.LevCusp.integral_zero_of_scaled {α : Type} {Ψ Ψ' : Finset α} (h : Ψ = Ψ') {L : AddSubgroup (Ψ → ℝ)}
    {L' : AddSubgroup (Ψ' → ℝ)} [Countable L] [Countable L'] {D : Set (Ψ → ℝ)} {D' : Set (Ψ' → ℝ)}
    {g : (Ψ → ℝ) → ℂ} {g' : (Ψ' → ℝ) → ℂ} {c : ℂ} {q : ℝ} (hq : 0 < q)
    (hg : ∀ s, g s = c * g' (q • fun τ => s ⟨τ.1, h ▸ τ.2⟩))
    (hD : IsAddFundamentalDomain L D volume) (hD' : IsAddFundamentalDomain L' D' volume)
    (hf : volume D < ⊤) (hf' : volume D' < ⊤) (hp' : 0 < volume D') (hc : Continuous g')
    (hb : ∃ C : ℝ, ∀ s, ‖g' s‖ ≤ C) (hL : ∀ p ∈ L, ∀ s, g (p + s) = g s)
    (hL' : ∀ p ∈ L', ∀ s, g' (p + s) = g' s) (h0 : ∫ s in D', g' s = 0) : ∫ s in D, g s = 0 := by sorry
