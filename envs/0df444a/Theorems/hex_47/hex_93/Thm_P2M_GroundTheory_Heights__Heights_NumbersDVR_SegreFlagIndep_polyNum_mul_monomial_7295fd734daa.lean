-- Prove2me | Theorems.hex_47.hex_93.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_polyNum_mul_monomial_7295fd734daa
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_polyNum_mul_monomial_7295fd734daa
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:52:26.000061+00:00
-- url     : https://prove2.me/theorems/47931a73-ab3d-55f6-8b78-22a2f3a59d98
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep poly Num mul monomial 7295fd734daa: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep poly Num mul monomial 7295fd734daa
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep poly Num mul monomial 7295fd734daa construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep poly Num mul monomial 7295fd734daa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/SegreFlagIndepHomogeneousImpliesGeneral.lean#L123-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/SegreFlagIndepHomogeneousImpliesGeneral.lean#L123-L131

import Mathlib
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_ba.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SegreFlagIndepHomogeneousImpliesGeneral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagIndep
variable {F : Type*} [Field F] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  (I : IFamily F ι) (V : Ideal (MRingOver F ι)) (e : ℕ)

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_polyNum_mul_monomial_7295fd734daa {N r : ℕ} (d : Fin N → K → ℤ) (Y : Fin r → K → ℤ)
    (A : MvPolynomial (Fin N) ℤ) (ν : Fin r →₀ ℕ) :
    polyNum I V e (Fin.append d Y) (rename (Fin.castAdd r) A * rename (Fin.natAdd N) (monomial ν 1)) =
      ∑ α ∈ A.support, A.coeff α * listNum I V e (monoList d α ++ monoList Y ν) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagIndep».«polyNum_mul_monomial» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_polyNum_mul_monomial_7295fd734daa
