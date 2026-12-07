-- Prove2me | Theorems.hex_1b.hex_f8.Thm_GlobalTheory_PackGlob_norm_prod_sub
-- name    : GlobalTheory.PackGlob.norm_prod_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:41:10.758405+00:00
-- url     : https://prove2.me/theorems/1bf8620d-d475-5f5e-9ce4-f7b399399f3d
-- title:
--   Pack Glob: norm prod sub
-- statement:
--   The Pack Glob construction uses the norm prod sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealVectorsAllPlacesOfLocalData.lean#L123-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealVectorsAllPlacesOfLocalData.lean#L123-L136

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_16.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_Adapted
import Definitions.hex_0d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryEmbeddingStabilizer
import Definitions.hex_20.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralRealUnitaryHaarEqProdUpqHaar
import Definitions.hex_02.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealVectorsAllPlacesOfLocalData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PackGlob
open GlobalTheory.PackLoc
variable {D : D7}

theorem GlobalTheory.PackGlob.norm_prod_sub {ι : Type} [Fintype ι] [DecidableEq ι] (a b : ι → ℂ) (τ : ι) (h : ∀ σ, σ ≠ τ → a σ = b σ) :
    ‖∏ σ, a σ - ∏ σ, b σ‖ = ∏ σ, if σ = τ then ‖a σ - b σ‖ else ‖b σ‖ := by sorry
