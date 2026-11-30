-- Prove2me | solution 1 for LevelTowerAlt.sum_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:46:37.415433+00:00
-- url     : https://prove2.me/submissions/bc226e76-36b4-4368-937f-cf7dd7b58652

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Theorems.hex_72.hex_0a.Thm_P2M_LevelTowerAlt_emb_uniq__0ca2cfa9a935
import Theorems.hex_96.hex_d5.Thm_LevelTowerAlt_dec_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E]
variable {W : Type} [AddCommGroup W] [Module ℂ W]
namespace LevelTowerAlt
theorem _root_.solution (s : 𝓞 E →+* ℂ) : ∑ j, coef j s * s (RingOfIntegers.basis E j) = 1 := by
  classical
  have h0 := emb_uniq₂ (W := ℂ) (w := fun t => ∑ j, coef j t * s (RingOfIntegers.basis E j))
    (w' := fun t => if t = s then 1 else 0) (fun a => by
      have h1 := dec_spec (W := ℂ) (RingHom.toAddMonoidHom s) a
      simp only [smul_eq_mul] at h1
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact h1.symm) s
  simpa using h0
end LevelTowerAlt
