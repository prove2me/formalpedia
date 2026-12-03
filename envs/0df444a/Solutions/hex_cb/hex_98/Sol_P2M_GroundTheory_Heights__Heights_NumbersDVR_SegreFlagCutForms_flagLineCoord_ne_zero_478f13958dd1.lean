-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutForms_flagLineCoord_ne_zero_478f13958dd1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T00:06:59.111714+00:00
-- url     : https://prove2.me/submissions/68dfec5e-fb3d-48c2-af71-4be5feab6391

import Mathlib
import Definitions.hex_ec.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutForms
import Definitions.hex_13.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutTools
import Definitions.hex_2a.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagBundleSectionFormsTools
import Definitions.hex_0f.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutForms
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_ae.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleSectionForms_chartPow_ne_zero_53c4f1e3f5a9
import Theorems.hex_99.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_flagLineCoord_flag_810cfc39ee3e
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GenericProjClosureDivisor
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutForms
open FlagBundleSectionForms (chartPow chartPow_ne_zero)
variable {Ω : Type} [Field Ω] {N : ℕ} {E : Type} [AddCommGroup E] [Module Ω E] {Φ : Type} [Field Φ] [Algebra Ω Φ]
namespace GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutForms
theorem _root_.solution (w w' e : Module.Basis (Fin N) Ω E)
    (hsame : ∀ i j : Fin N, i < j → w.repr (w' i) j = 0) (t : Fin N → Φ) (ht : AlgebraicIndependent Ω t)
    (k : ℕ) (hk : k < N) : flagLineCoord w' w e t (k + 1) ⟨k, hk⟩ ≠ 0 := by
  intro h0
  have h1 := flagLineCoord_flag w w' e hsame t k hk
  rw [h0, mul_zero] at h1
  have h2 : flagLineCoord w w e t (k + 1) ⟨k, hk⟩ = ∑ i, w.repr (e i) ⟨k, hk⟩ • t i := by
    unfold flagLineCoord
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · rw [Module.Basis.repr_self, Finsupp.single_eq_same, map_one, mul_one]
      unfold flagCoord
      rw [if_pos (Nat.lt_succ_self k)]
      exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, mul_comm]
    · intro j _ hj
      rw [Module.Basis.repr_self, Finsupp.single_apply, if_neg hj, map_zero, mul_zero]
    · simp
  rw [h2] at h1
  have hz := Fintype.linearIndependent_iff.mp ht.linearIndependent _ h1
  have hc : w.coord ⟨k, hk⟩ = 0 := e.ext fun i => by simpa using hz i
  have := congrArg (fun f => f (w ⟨k, hk⟩)) hc
  simp at this
end GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutForms
