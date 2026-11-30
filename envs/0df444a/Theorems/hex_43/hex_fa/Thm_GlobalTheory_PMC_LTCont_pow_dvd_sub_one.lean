-- Prove2me | Theorems.hex_43.hex_fa.Thm_GlobalTheory_PMC_LTCont_pow_dvd_sub_one
-- name    : GlobalTheory.PMC.LTCont.pow_dvd_sub_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:14:51.94675+00:00
-- url     : https://prove2.me/theorems/43fa106a-17bf-51d1-a61e-814ee6bd6301
-- title:
--   LTCont: pow dvd sub one
-- statement:
--   The LTCont construction uses the pow dvd sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LubinTateCharacterContinuous.lean#L18-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LubinTateCharacterContinuous.lean#L18-L90

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_0d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankInfMaximalUnramifiedExtension
import Definitions.hex_12.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LubinTateCharacterContinuous
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.PMC
open ValuativeRel GroundTheory.LocalField GroundTheory.LocalField.FormalGroup GlobalTheory.PZ.LTExist
open GlobalTheory GlobalTheory.PMC GlobalTheory.PMC.LTCont
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]

theorem GlobalTheory.PMC.LTCont.pow_dvd_sub_one {π : 𝒪[K]} (hπ : Irreducible π) {z : ℕ → Ω} (hz0 : z 0 = 0) (hz1 : z 1 ≠ 0)
    (hz : ∀ n, algebraMap K Ω (π : K) * z (n + 1) + z (n + 1) ^ Nat.card 𝓀[K] = z n)
    {a : 𝒪[K]} {φ : PowerSeries 𝒪[K]} (h0 : PowerSeries.constantCoeff φ = 0)
    (h1 : PowerSeries.coeff 1 φ = a)
    (h2 : PowerSeries.C π * φ + φ ^ Nat.card 𝓀[K] =
      PowerSeries.subst (PowerSeries.C π * PowerSeries.X + PowerSeries.X ^ Nat.card 𝓀[K] :
        PowerSeries 𝒪[K]) φ) (n : ℕ)
    (h3 : HasSum (fun k => algebraMap K Ω ((PowerSeries.coeff k φ : 𝒪[K]) : K) * z n ^ k) (z n)) :
    π ^ n ∣ a - 1 := by sorry
