-- Prove2me | Theorems.hex_44.hex_24.Thm_LevelTowerAlt_relIndex_matrix
-- name    : LevelTowerAlt.relIndex_matrix
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:27:23.614329+00:00
-- url     : https://prove2.me/theorems/4424fac8-060a-5b8e-82cc-1dcf0d94b684
-- title:
--   Level Tower Alt: rel Index matrix
-- statement:
--   The Level Tower Alt construction uses the rel Index matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/FiniteOfTorsion.lean#L156-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/FiniteOfTorsion.lean#L156-L204

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Definitions.hex_5c.hex_98.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FiniteOfTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate ComplexOrder
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] {M N : Type} [AddCommGroup M] [Module (𝓞 E) M] [AddCommGroup N]
  [Module (𝓞 E) N]

theorem LevelTowerAlt.relIndex_matrix {r : ℕ} {v w : Fin r → M} (hv : LinearIndependent (𝓞 E) v)
    (hw : LinearIndependent (𝓞 E) w) (A : Matrix (Fin r) (Fin r) (𝓞 E)) (hA : ∀ b, w b = ∑ a, A a b • v a) :
    A.det ≠ 0 ∧ (Submodule.span (𝓞 E) (Set.range w)).toAddSubgroup.relIndex
      (Submodule.span (𝓞 E) (Set.range v)).toAddSubgroup = (Algebra.norm ℤ A.det).natAbs := by sorry
