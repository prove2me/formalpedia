-- Prove2me | Theorems.hex_31.hex_76.Thm_GlobalTheory_MinorWeight_good_mnr_ne
-- name    : GlobalTheory.MinorWeight.good_mnr_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:19:23.676665+00:00
-- url     : https://prove2.me/theorems/3176dc87-c333-5764-91d4-410a7d7d88eb
-- title:
--   Minor Weight: good mnr ne
-- statement:
--   The Minor Weight construction uses the good mnr ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MinorProductTorusWeightBlockTranslates.lean#L159-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MinorProductTorusWeightBlockTranslates.lean#L159-L163

import Mathlib
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinorProductTorusWeightBlockTranslates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MinorWeight
variable {D : D7} {m n : ℕ}

theorem GlobalTheory.MinorWeight.good_mnr_ne {τ ρ : D.what₂.Tau} (hρ : ρ ≠ τ) (p p₀ k : ℕ) (r : Fin k → ℕ) :
    ∃ e, Good τ p (mnr ρ p₀ k r : MvPolynomial (FVar D m n) ℂ) e := by sorry
