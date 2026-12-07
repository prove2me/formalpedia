-- Prove2me | Theorems.hex_3c.hex_06.Thm_GlobalTheory_LevScalar_isIntegral_eig_of_congr
-- name    : GlobalTheory.LevScalar.isIntegral_eig_of_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:42:53.045427+00:00
-- url     : https://prove2.me/theorems/3c061d02-9885-5aa6-8d6d-c96be651f671
-- title:
--   Lev Scalar: is Integral eig of congr
-- statement:
--   The Lev Scalar construction uses the is Integral eig of congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverComparisonScalarEqOne.lean#L16-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverComparisonScalarEqOne.lean#L16-L71

import Mathlib
import Definitions.hex_65.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenScal
import Definitions.hex_96.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalLevelComponentsDoubleCosetsCongruenceStatement
import Definitions.hex_0b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverComparisonScalarEqOne
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
open GlobalTheory GlobalTheory.LevScalar
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] {r : ℕ}

theorem GlobalTheory.LevScalar.isIntegral_eig_of_congr (Λ : Submodule (𝓞 E) (Fin r → E)) (hfg : Λ.FG)
    (hsp : Submodule.span E (Λ : Set (Fin r → E)) = ⊤) (M : ℕ) (hM : M ≠ 0) (A : Matrix (Fin r) (Fin r) E)
    (hA : ∀ x ∈ Λ, ∃ y ∈ Λ, A *ᵥ x - x = M • y) (τ : E →+* ℂ) (w : Fin r → ℂ) (hw : w ≠ 0) (lam : ℂ)
    (he : w ᵥ* A.map τ = lam • w) : IsIntegral ℤ ((lam - 1) / M) := by sorry
