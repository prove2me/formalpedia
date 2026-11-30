-- Prove2me | Theorems.hex_28.hex_96.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeSection_main_48a474c490de
-- name    : P2M_GroundTheory_Heights__Heights_LinearPrimeSection_main_48a474c490de
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:41:48.05598+00:00
-- url     : https://prove2.me/theorems/2896674f-7b73-5a2d-8c84-9ccbba219db4
-- title:
--   P2 M Ground Theory Heights  Heights Linear Prime Section main 48a474c490de: P2 M Ground Theory Heights  Heights Linear Prime Section main 48a474c490de
-- statement:
--   The P2 M Ground Theory Heights  Heights Linear Prime Section main 48a474c490de construction uses the P2 M Ground Theory Heights  Heights Linear Prime Section main 48a474c490de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeCut.lean#L222-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeCut.lean#L222-L341

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_d1.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinPrimeCut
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
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.LinearPrimeSection
variable {T : Type} [Fintype T] {k : Type} [Field k]

theorem P2M_GroundTheory_Heights__Heights_LinearPrimeSection_main_48a474c490de {n : ℕ} (α : T → k) (M : T → Fin (n + 2) → k) (hα : Submodule.span ℤ (Set.range α) = ⊤)
    (hM : LinFormsIndep M) (c : T) (hc : graphSecond c ∉ linPrime α M) :
    ∃ M' : T → Fin (n + 1) → k, LinFormsIndep M' ∧
      divSupp (linPrime α M) (graphSecond c) = {linPrime α M'} ∧
      multAt (linPrime α M ⊔ Ideal.span {graphSecond c}) (linPrime α M') = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LinearPrimeSection».«main» := P2M_GroundTheory_Heights__Heights_LinearPrimeSection_main_48a474c490de
