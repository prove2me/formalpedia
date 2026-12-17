-- Prove2me | solution 1 for GlobalTheory.T.block_model_pos_frame_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:07:06.196942+00:00
-- url     : https://prove2.me/submissions/c397dfd4-b76b-4155-a4fd-05b3ceaf4c96

import Mathlib
import Definitions.hex_bb.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockModelPosFrameBound
import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_6f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockModelPosFrameBoundStatement
import Theorems.hex_98.hex_26.Thm_GlobalTheory_CurvInterp_Block_blockModel_bounds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.CurvInterp
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (e m : ℕ) (σ : Fin m → Option (Fin e)) (ι : Type) [Fintype ι] (μ : ι → ℕ) (ρ : ℝ) (U : Set (Fin e → ℂ)) (H : ∀ τ, (Fin e → ℂ) → Matrix (Fin (μ τ)) (Fin (μ τ)) ℂ), 0 < ρ → punct σ ρ ⊆ U → IsBlockModel ρ U H → ∃ ρ' C : ℝ, 0 < ρ' ∧ ρ' ≤ ρ ∧ ∀ τ, GlobalTheory.HermFrame.IsPosFrame (punct σ ρ') (H τ) ∧ GlobalTheory.HermFrame.OneFormBound (punct σ ρ') (fun _ => (1 : Matrix (Fin (μ τ)) (Fin (μ τ)) ℂ)) (modelGram σ) (GlobalTheory.HermFrame.conn (H τ)) C ∧ GlobalTheory.HermFrame.TwoFormBound (punct σ ρ') (H τ) (modelGram σ) (GlobalTheory.HermFrame.curv (H τ)) C := by
  first | exact @GlobalTheory.CurvInterp.Block.blockModel_bounds | exact GlobalTheory.CurvInterp.Block.blockModel_bounds | (intros; apply GlobalTheory.CurvInterp.Block.blockModel_bounds <;> assumption)
end _root_.GlobalTheory.T
