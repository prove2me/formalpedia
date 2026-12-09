-- Prove2me | Theorems.hex_44.hex_c8.Thm_GlobalTheory_CompanionTheory_JSUnit_norm_loc
-- name    : GlobalTheory.CompanionTheory.JSUnit.norm_loc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T00:32:07.908965+00:00
-- url     : https://prove2.me/theorems/44c8ac8c-432e-5a40-b1b6-61328255b2bc
-- title:
--   JSUnit: norm loc
-- statement:
--   The JSUnit construction uses the norm loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitForm.lean#L35-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitForm.lean#L35-L53

import Mathlib
import Definitions.hex_32.hex_4d.Def_P2M_Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_lift_levelP_alt__5bbeee27cb21a42c
import Definitions.hex_d9.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalEqTwistNormalised
import Definitions.hex_d8.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvariantHermitianFormCuspidalRep
import Definitions.hex_bf.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspRapidDecaySiegelGL
import Definitions.hex_d3.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitForm
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.LFun PositivityTheory.JacquetShalikaLocal
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JSUnit
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CompanionTheory.JSUnit.norm_loc (π : CuspSub E a) (H : π.V →ₗ⋆[ℂ] π.V →ₗ[ℂ] ℂ) (hp : ∀ φ, φ ≠ 0 → 0 < (H φ φ).re)
    (hi : ∀ k φ ψ, H (π.op (.fin k) φ) (π.op (.fin k) ψ) = H φ ψ) (χ : HChar E) {ω : HChar E} (hu : ω.IsUnitary)
    (hω : (π.twist χ).HasCentChar ω) (ha : a ≠ 0) (w : HeightOneSpectrum (𝓞 E)) (g : GL (Fin a) (w.adicCompletion E)) :
    ‖((χ.loc w (GeneralLinearGroup.det g) : ℂˣ) : ℂ)‖ = 1 := by sorry
