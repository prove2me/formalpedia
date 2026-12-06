-- Prove2me | Theorems.hex_1c.hex_2d.Thm_PositivityTheory_SA_eq_top_of_lines
-- name    : PositivityTheory.SA.eq_top_of_lines
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:00:07.686929+00:00
-- url     : https://prove2.me/theorems/1c2d7a3b-73f4-5b99-929a-8b75c1164bd4
-- title:
--   SA: eq top of lines
-- statement:
--   The SA construction uses the eq top of lines property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/UnitaryDensity/EqTopOfLines.lean#L255-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/UnitaryDensity/EqTopOfLines.lean#L255-L291

import Definitions.hex_76.hex_7c.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_UnitaryDensity_Cayley
import Definitions.hex_1e.hex_6e.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ConstOfGood
import Definitions.hex_6f.hex_26.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_UniqPlugPl
import Definitions.hex_b7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryMatrixEqProdQuasiReflectionsStatement
import Definitions.hex_8d.hex_ea.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_UnitaryDensity_EqTopOfLines
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SA
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
open Formalism.IndefR.Fin.Refl

theorem PositivityTheory.SA.eq_top_of_lines (hc : IsCMExt F E σ) (hJ : IsHermND σ Jᵀ) {L : Subgroup (UA σ J)} (hL : HasLines L)
    (hcl : IsClosed (L : Set (UA σ J))) (g : UA σ J) : g ∈ L := by sorry
