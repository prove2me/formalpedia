-- Prove2me | Theorems.hex_17.hex_30.Thm_GlobalTheory_Chain_RealIt_TensorGlob_glue_update
-- name    : GlobalTheory.Chain.RealIt.TensorGlob.glue_update
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:24:11.398378+00:00
-- url     : https://prove2.me/theorems/17305964-5215-5840-b450-a522abc2d826
-- title:
--   Tensor Glob: glue update
-- statement:
--   The Tensor Glob construction uses the glue update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGlobalFockIntertwinerTensorRealPlaces.lean#L43-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGlobalFockIntertwinerTensorRealPlaces.lean#L43-L50

import Mathlib
import Definitions.hex_71.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChosenSeries
import Definitions.hex_de.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGlobalFockIntertwinerTensorRealPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Matrix GlobalTheory.Chain GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.RealIt GlobalTheory.Chain.RealIt.TensorGlob
variable {D : D7}
open Classical

theorem GlobalTheory.Chain.RealIt.TensorGlob.glue_update {a b : ℕ} (P : D.what₂.Tau → LPol b a) (τ : D.what₂.Tau) (p : LPol b a) :
    glue (Function.update P τ p) = MvPolynomial.rename (fun s => (τ, s)) p *
      ∏ ρ ∈ Finset.univ.erase τ, MvPolynomial.rename (fun s => (ρ, s)) (P ρ) := by sorry
