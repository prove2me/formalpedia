-- Prove2me | Theorems.hex_1a.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_covolZ_eq_of_family_b0383648b6ee
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_covolZ_eq_of_family_b0383648b6ee
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T11:59:01.360408+00:00
-- url     : https://prove2.me/theorems/1a4cfa44-95f5-5712-b98e-59cf1d5dd028
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Fuller Data covol Z eq of family b0383648b6ee: P2 M Ground Theory Heights  Heights Nine Statements Fuller Data covol Z eq of family b0383648b6ee
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Fuller Data covol Z eq of family b0383648b6ee construction uses the P2 M Ground Theory Heights  Heights Nine Statements Fuller Data covol Z eq of family b0383648b6ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CardZBasisEqMulFinrank.lean#L235-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CardZBasisEqMulFinrank.lean#L235-L265

import Mathlib
import Definitions.hex_bf.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_Covolume
import Definitions.hex_f9.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_GramLieEqConjTransposeMul
import Definitions.hex_7f.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CardZBasisEqMulFinrank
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField NumberField.ComplexEmbedding GroundTheory.Heights₂.Heights.LowerBoundFree
  Module Matrix
open scoped Matrix ComplexConjugate Kronecker
open GroundTheory.Heights₂.Heights.NineStatements.FullerData
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
  (D : FullerData II Ψ K ι Ω E Em)

theorem P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_covolZ_eq_of_family_b0383648b6ee {z : (Σ k, ι k) → ℂ} (hz : z ∈ D.Xo) {I : Submodule (𝓞 Em) (Fin D.N → Em)}
    (hI : D.herm.IsIso I) {ρ : ℕ} {v : Fin ρ → Fin D.N → Em} (hv : IsNzFamily I ρ v)
    (hex : ∃ m, ∃ b : Fin m → Fin D.N → Em, IsZBasis I b) :
    D.covolZ z I =
      (∏ τ, (D.herm.gramLie (D.j_le.trans (Nat.sub_le _ _)) (D.per z τ) τ v).det.re) /
          ((Submodule.span (𝓞 Em) (Set.range v)).toAddSubgroup.relIndex I.toAddSubgroup : ℝ) *
        |(discr Em : ℝ)| ^ ((ρ : ℝ) / 2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«FullerData».«covolZ_eq_of_family» := P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_covolZ_eq_of_family_b0383648b6ee
