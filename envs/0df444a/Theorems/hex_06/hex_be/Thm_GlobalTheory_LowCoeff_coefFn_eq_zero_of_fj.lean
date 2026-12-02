-- Prove2me | Theorems.hex_06.hex_be.Thm_GlobalTheory_LowCoeff_coefFn_eq_zero_of_fj
-- name    : GlobalTheory.LowCoeff.coefFn_eq_zero_of_fj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:10:34.550228+00:00
-- url     : https://prove2.me/theorems/06beba27-f101-52a4-b1b3-33f8cde9aef1
-- title:
--   Low Coeff: coef Fn eq zero of fj
-- statement:
--   The Low Coeff construction uses the coef Fn eq zero of fj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/MemFormsLowCoeffsVanishIffFourierJacobi.lean#L66-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/MemFormsLowCoeffsVanishIffFourierJacobi.lean#L66-L118

import Mathlib
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_b9.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_QatOfBridgeAlt
import Definitions.hex_23.hex_37.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_MaximalCuspKernels_MaxCuspsTie
import Definitions.hex_33.hex_71.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LinkFD
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_93.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MaxCuspKilledCoefficientEqZero
import Definitions.hex_6f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MaxCuspsIffKilledCoeffVanish
import Definitions.hex_d2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsMaximalMemSpan
import Definitions.hex_c7.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MemFormsLowCoeffsVanishIffFourierJacobi
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.LowCoeff
open ReciprocityTheory.ChartRestriction.G.FD NumberField Formalism.L2.Pj.FJ Formalism.L2.Pj.QAt
open MeasureTheory GlobalTheory.TorusFourier GlobalTheory.MaxCuspKilled
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r ρ : ℕ}

theorem GlobalTheory.LowCoeff.coefFn_eq_zero_of_fj (X : Data E r) (cu : CuspFD X ρ) (hbas : ∃ bs, IsZBasis X cu bs) (la : Wt X.Ψ r)
    (hchi : ∀ β ∈ zGam X cu, ∀ γ ∈ X.Γ, (γ : Matrix (Fin r) (Fin r) E) = zMatE X cu.e β → X.χ la γ = 1)
    (P : Frame X.Ψ r → ℂ) (hsec : X.IsSec la P) (χ : Matrix (Fin ρ) (Fin ρ) E) (hχ : IsExpoFD X cu χ)
    (η : Fin ρ → E) (hηΛ : (∑ a, η a • cu.e a) ∈ X.Λ)
    (hP : ∀ y ∈ X.dom, X.fj la (∑ a, η a • cu.e a) (fun τ => (τ.1 (hq χ η)).re) P y = 0) :
    ∀ x ∈ X.dom, coefFn (zAct X cu) (phZ X cu χ) P x = 0 := by sorry
