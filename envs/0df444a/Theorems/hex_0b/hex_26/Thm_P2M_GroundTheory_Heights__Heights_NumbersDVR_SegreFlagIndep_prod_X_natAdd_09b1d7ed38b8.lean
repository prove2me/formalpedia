-- Prove2me | Theorems.hex_0b.hex_26.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_prod_X_natAdd_09b1d7ed38b8
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_prod_X_natAdd_09b1d7ed38b8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:52:32.806182+00:00
-- url     : https://prove2.me/theorems/0b265758-6402-5df1-9d8d-e0b04d18a9e6
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep prod X nat Add 09b1d7ed38b8: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep prod X nat Add 09b1d7ed38b8
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep prod X nat Add 09b1d7ed38b8 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep prod X nat Add 09b1d7ed38b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/SegreFlagIndepHomogeneousImpliesGeneral.lean#L145-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/SegreFlagIndepHomogeneousImpliesGeneral.lean#L145-L149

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_prod_X_natAdd_09b1d7ed38b8 (N n : ℕ) :
    (∏ j : Fin n, X (Fin.natAdd N j) : MvPolynomial (Fin (N + n)) ℤ) =
      rename (Fin.natAdd N) (monomial (∑ j : Fin n, Finsupp.single j 1) 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagIndep».«prod_X_natAdd» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_prod_X_natAdd_09b1d7ed38b8
