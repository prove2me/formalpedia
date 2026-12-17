-- Prove2me | Theorems.hex_35.hex_43.Thm_GlobalTheory_CurvInterp_bound_conn_sub_curv
-- name    : GlobalTheory.CurvInterp.bound_conn_sub_curv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:00:10.852953+00:00
-- url     : https://prove2.me/theorems/35431249-5305-5c72-88d8-2997c23817a2
-- title:
--   Curv Interp: bound conn sub curv
-- statement:
--   The Curv Interp construction uses the bound conn sub curv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneFormBoundConnectionDifference.lean#L51-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneFormBoundConnectionDifference.lean#L51-L140

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_06.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosDefContinuousCompactNormEquivStatement
import Definitions.hex_a2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeModelGramNormStatement
import Definitions.hex_e5.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionFormCompactBoundStatement
import Definitions.hex_f7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureCompactBoundStatement
import Definitions.hex_a6.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionDifference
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
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.CurvInterp
open GlobalTheory.HermFrame

theorem GlobalTheory.CurvInterp.bound_conn_sub_curv : ∀ (e m n : ℕ) (σ : Fin m → Option (Fin e)) (ρ C : ℝ)
    (H₀ H : (Fin e → ℂ) → Matrix (Fin n) (Fin n) ℂ), 0 < ρ →
    GlobalTheory.HermFrame.IsPosFrame (Metric.ball 0 ρ) H₀ →
    GlobalTheory.HermFrame.OneFormBound (punct σ ρ) (fun _ => (1 : Matrix (Fin n) (Fin n) ℂ)) (modelGram σ)
      (GlobalTheory.HermFrame.conn H) C →
    ∃ ρ' C' : ℝ, 0 < ρ' ∧ ρ' ≤ ρ ∧
      GlobalTheory.HermFrame.OneFormBound (punct σ ρ') H₀ (modelGram σ)
        (fun z ξ => GlobalTheory.HermFrame.conn H z ξ - GlobalTheory.HermFrame.conn H₀ z ξ) C' ∧
      GlobalTheory.HermFrame.TwoFormBound (punct σ ρ') H₀ (modelGram σ) (GlobalTheory.HermFrame.curv H₀) C' := by sorry
