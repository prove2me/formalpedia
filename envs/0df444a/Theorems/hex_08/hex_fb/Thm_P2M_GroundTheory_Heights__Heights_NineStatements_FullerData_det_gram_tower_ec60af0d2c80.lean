-- Prove2me | Theorems.hex_08.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_det_gram_tower_ec60af0d2c80
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_det_gram_tower_ec60af0d2c80
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T11:59:01.481122+00:00
-- url     : https://prove2.me/theorems/08fbbf90-bb2c-513d-a3dd-eec44e001de7
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Fuller Data det gram tower ec60af0d2c80: P2 M Ground Theory Heights  Heights Nine Statements Fuller Data det gram tower ec60af0d2c80
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Fuller Data det gram tower ec60af0d2c80 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Fuller Data det gram tower ec60af0d2c80 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CardZBasisEqMulFinrank.lean#L201-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CardZBasisEqMulFinrank.lean#L201-L233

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
open Classical

theorem P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_det_gram_tower_ec60af0d2c80 {z : (Σ k, ι k) → ℂ} (hz : z ∈ D.Xo) {I : Submodule (𝓞 Em) (Fin D.N → Em)}
    (hI : D.herm.IsIso I) {ρ : ℕ} {v : Fin ρ → Fin D.N → Em} (hv : ∀ a, v a ∈ I)
    (hli : LinearIndependent (𝓞 Em) v) :
    (Matrix.of fun p q =>
        D.hodgeInner z (towerZBasis hli p : Fin D.N → Em) (towerZBasis hli q : Fin D.N → Em)).det =
      |(discr Em : ℝ)| ^ ρ *
        ∏ τ, ((D.herm.gramLie (D.j_le.trans (Nat.sub_le _ _)) (D.per z τ) τ v).det.re) ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«FullerData».«det_gram_tower» := P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_det_gram_tower_ec60af0d2c80
