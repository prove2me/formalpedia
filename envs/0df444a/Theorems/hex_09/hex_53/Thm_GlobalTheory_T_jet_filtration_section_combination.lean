-- Prove2me | Theorems.hex_09.hex_53.Thm_GlobalTheory_T_jet_filtration_section_combination
-- name    : GlobalTheory.T.jet_filtration_section_combination
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T09:16:04.34949+00:00
-- url     : https://prove2.me/theorems/09535764-202d-56ee-ba88-22a91efdbaaa
-- title:
--   T: jet filtration section combination
-- statement:
--   The T construction uses the jet filtration section combination property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetFiltrationSectionCombinationStatement.lean#L536-L537
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetFiltrationSectionCombinationStatement.lean#L536-L537

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_c1.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValRConstHom
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_94.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentLinearCombinationIsTangent
import Definitions.hex_36.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetFiltrationSectionCombinationStatement
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop

theorem GlobalTheory.T.jet_filtration_section_combination : ∀ (K'' : Type) [Field K''] [NumberField K''] (P : Out.PolAV (Sp K'')) (m : ℕ) (v' : Fin m → (epsR K'' ⟶ P.A)) (x : Fin m → K'') (n r : ℕ) (b : Fin r → (lbPow P.L (4 * n)).Sec) (i₀ : (lbPow P.L (4 * n)).ι) (c₀ : K''), IsLieBasis v' → x ≠ 0 → 1 ≤ n → Function.Bijective (fun c : Fin r → K'' => secComb P.A.hom c b) → ⊤ ≤ (eSec P.A) ⁻¹ᵁ (lbPow P.L (4 * n)).U i₀ → c₀ ≠ 0 → ∀ i ≤ n, ∃ c ∈ filt (jetFun (tanComb x v') i₀ c₀ b) i, jetFun (tanComb x v') i₀ c₀ b i c ≠ 0 := by sorry
