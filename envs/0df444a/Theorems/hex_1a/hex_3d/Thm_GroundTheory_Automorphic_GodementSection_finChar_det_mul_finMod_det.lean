-- Prove2me | Theorems.hex_1a.hex_3d.Thm_GroundTheory_Automorphic_GodementSection_finChar_det_mul_finMod_det
-- name    : GroundTheory.Automorphic.GodementSection.finChar_det_mul_finMod_det
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:26:15.072434+00:00
-- url     : https://prove2.me/theorems/1a3dff98-9af9-4da5-a6fe-da4707820706
-- title:
--   Godement Section: fin Char det mul fin Mod det
-- statement:
--   The Godement Section construction uses the fin Char det mul fin Mod det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionFactor.lean#L695-L729
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionFactor.lean#L695-L729

import Mathlib
import Definitions.hex_31.hex_e3.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionUnramified
import Definitions.hex_ff.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionLocal
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_61.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_FiniteIdeleDecomp
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Matrix Filter
  Topology
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Automorphic.GodementSection.finChar_det_mul_finMod_det (χ₁ : HeckeCharacter K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hχ₁ : ∀ v, v.asIdeal ∣ χ₁.conductor → v ∈ S) {g : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)}
    (hg : ∀ v ∉ S, glAt v g ∈ GLnLocal.integralGL (v.adicCompletion K) 2) (s : ℂ) :
    (finChar χ₁ (Matrix.GeneralLinearGroup.det g) : ℂ) *
        ((finMod (Matrix.GeneralLinearGroup.det g) : ℝ) : ℂ) ^ s =
      ∏ v ∈ S, ((localChar χ₁ v (Matrix.GeneralLinearGroup.det (glAt v g)) : ℂˣ) : ℂ) *
        GodementSectionLocal.modPow
          ((Matrix.GeneralLinearGroup.det (glAt v g) : (v.adicCompletion K)ˣ) : v.adicCompletion K) s := by sorry
