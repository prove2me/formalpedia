-- Prove2me | Theorems.hex_0f.hex_d8.Thm_Formalism_L2_Th1_F2_dens_vadd
-- name    : Formalism.L2.Th1.F2.dens_vadd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:07:06.389149+00:00
-- url     : https://prove2.me/theorems/0fd81073-9343-56f0-8036-49d27eb8f26a
-- title:
--   F2: dens vadd
-- statement:
--   The F2 construction uses the dens vadd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/ComplexLatticeClosure/LatticeAreaPositivity/DensityIntegrableFundDomain.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/ComplexLatticeClosure/LatticeAreaPositivity/DensityIntegrableFundDomain.lean#L48-L52

import Definitions.hex_9e.hex_1a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_ThetaTranslationOperatorApply
import Definitions.hex_d9.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_GoodModelLattice
import Definitions.hex_cc.hex_11.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_DensityIntegrableFundDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate Pointwise
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F2
open Formalism.L2.GlobalTheoryTheory Formalism.MainNotions

theorem Formalism.L2.Th1.F2.dens_vadd (d : ℕ) (Λ : AddSubgroup ℂ) (G : ℂ → ℂ) (hG : IsTheta0 d Λ G) (g : Λ) (z : ℂ) :
    dens Λ G (g +ᵥ z) = dens Λ G z := by sorry
