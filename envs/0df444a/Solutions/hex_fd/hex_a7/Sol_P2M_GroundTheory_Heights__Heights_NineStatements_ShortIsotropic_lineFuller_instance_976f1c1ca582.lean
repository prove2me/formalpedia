-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_lineFuller_instance_976f1c1ca582
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:48:56.236829+00:00
-- url     : https://prove2.me/submissions/e38420b6-6742-4636-a454-5a9827d3e3ec

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_3b.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ShortIsotropic
import Theorems.hex_20.hex_76.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_proof_491d760f3cfa
import Theorems.hex_36.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_gauss_integralBasisBound_3f5bc994c654
import Theorems.hex_1d.hex_87.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_lineFuller_point_1492dd6f2aa9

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
open GroundTheory.Heights₂.Heights.NineStatements.ShortIsotropic
namespace GroundTheory.Heights₂.Heights.NineStatements.ShortIsotropic
theorem _root_.solution :
    LineFuller.lineFullerZero.herm.IsIso (LineFuller.lineFullerZero.herm.shortSpan
      (LineFuller.lineFullerZero.per (fun _ => 1)) (Real.sqrt 1)⁻¹) :=
  proof _ _ lineFuller_point 1 gauss_integralBasisBound
end GroundTheory.Heights₂.Heights.NineStatements.ShortIsotropic
