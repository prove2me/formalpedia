-- Prove2me | Theorems.hex_33.hex_39.Thm_P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_inner_mono_dd7600eca9e1
-- name    : P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_inner_mono_dd7600eca9e1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T02:32:47.507213+00:00
-- url     : https://prove2.me/theorems/3339aba4-e642-5e76-b407-72fa7c68d98b
-- title:
--   P2 M Ground Theory Heights  Heights Projective Line Sections inner mono dd7600eca9e1: P2 M Ground Theory Heights  Heights Projective Line Sections inner mono dd7600eca9e1
-- statement:
--   The P2 M Ground Theory Heights  Heights Projective Line Sections inner mono dd7600eca9e1 construction uses the P2 M Ground Theory Heights  Heights Projective Line Sections inner mono dd7600eca9e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MonomialBases/ProjectiveLineSections.lean#L82-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MonomialBases/ProjectiveLineSections.lean#L82-L97

import Mathlib
import Definitions.hex_82.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization
import Definitions.hex_ed.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeExact
import Definitions.hex_b1.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_MonomialBases_ProjectiveLineSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry NumberField TensorProduct GroundTheory.Arith.SchemeCoh Matrix
open ProjScheme SectionsLatticeFS
noncomputable section
open GroundTheory.Heights₂.Heights.ProjectiveLineSections
variable (hfin : SectionsLattice.Finite.Statement) (hl2 : SectionsLattice.L2.Statement)
  (hflat : PNFlat.Statement.{0}) (hred : PNReduced.Statement.{0})
  (hf : FSContinuousFrame.Statement.{0}) (hc : FSNormConj.Statement.{0})
  (hs : FSFullSupport.Statement) (hci : FSConjInvariant.Statement)

theorem P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_inner_mono_dd7600eca9e1 (hm : L2MonomialOrthogonality.Statement) (n : ℕ) (σ : ℚ →+* ℂ) (k l : Fin (n + 1)) :
    ((bundle hfin hl2 hflat hred hf hc hs hci n).metric.form σ).inner
        ((1 : ComplexAt σ) ⊗ₜ[𝓞 ℚ] monoSection n k) ((1 : ComplexAt σ) ⊗ₜ[𝓞 ℚ] monoSection n l) =
      if k = l then
        ((((k : ℕ).factorial * (n - k).factorial : ℕ) / (n + 1).factorial : ℝ) : ℂ)
      else 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ProjectiveLineSections».«inner_mono» := P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_inner_mono_dd7600eca9e1
