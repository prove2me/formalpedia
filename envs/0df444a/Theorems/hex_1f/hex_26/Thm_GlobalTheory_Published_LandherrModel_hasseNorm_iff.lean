-- Prove2me | Theorems.hex_1f.hex_26.Thm_GlobalTheory_Published_LandherrModel_hasseNorm_iff
-- name    : GlobalTheory.Published.LandherrModel.hasseNorm_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:08:10.067001+00:00
-- url     : https://prove2.me/theorems/1f26a7d3-c867-5755-9e39-625a43202e53
-- title:
--   Landherr Model: hasse Norm iff
-- statement:
--   The Landherr Model construction uses the hasse Norm iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AdelicLattices₂/ThreeNeSqAddSq.lean#L150-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AdelicLattices₂/ThreeNeSqAddSq.lean#L150-L158

import Mathlib
import Definitions.hex_45.hex_86.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__AlgebraMapNormOfBasisOneSqrt_07cf76d090f2548e
import Definitions.hex_46.hex_3d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__ThreeNeSqAddSq_1d50bb000ba911cd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Matrix TensorProduct ComplexConjugate
open ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.LandherrModel

theorem GlobalTheory.Published.LandherrModel.hasseNorm_iff (H : HasseNorm) (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)] (a : K) (ha : a ≠ 0) :
    ((∀ v : HeightOneSpectrum (𝓞 K), ∃ z : v.adicCompletion K ⊗[K] L,
      Algebra.norm (v.adicCompletion K) z = algebraMap K (v.adicCompletion K) a) ∧
    (∀ v : InfinitePlace K, ∃ z : v.Completion ⊗[K] L,
      Algebra.norm v.Completion z = algebraMap K v.Completion a)) ↔
    ∃ x : L, Algebra.norm K x = a := by sorry
