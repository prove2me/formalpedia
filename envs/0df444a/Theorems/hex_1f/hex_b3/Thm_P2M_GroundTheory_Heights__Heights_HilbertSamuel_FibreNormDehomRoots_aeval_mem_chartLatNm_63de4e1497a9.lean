-- Prove2me | Theorems.hex_1f.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormDehomRoots_aeval_mem_chartLatNm_63de4e1497a9
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormDehomRoots_aeval_mem_chartLatNm_63de4e1497a9
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:32:19.435236+00:00
-- url     : https://prove2.me/theorems/1fb35629-9142-57ca-881e-772e368466c4
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Dehom Roots aeval mem chart Lat Nm 63de4e1497a9: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Dehom Roots aeval mem chart
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Dehom Roots aeval mem chart Lat Nm 63de4e1497a9 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Dehom Roots aeval mem chart Lat Nm 63de4e1497a9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PFibreNormDehomRoots.lean#L62-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PFibreNormDehomRoots.lean#L62-L76

import Mathlib
import Definitions.hex_95.hex_45.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormDehomRoots
import Definitions.hex_7a.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFormsGeneric
import Definitions.hex_50.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullSectionIntegral
import Definitions.hex_34.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCharpolyRootLift
import Definitions.hex_2b.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PFibreNormDehomRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormDehomRoots
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormDehomRoots_aeval_mem_chartLatNm_63de4e1497a9 {y : (Σ k, ι k) → Ω} {g : MRing ι} {d : K → ℕ} (hg : IsMultiHomog g d) :
    aeval y g ∈ chartLatNm y (fun k => ((1 * d k : ℕ) : ℤ)) 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreNormDehomRoots».«aeval_mem_chartLatNm» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormDehomRoots_aeval_mem_chartLatNm_63de4e1497a9
