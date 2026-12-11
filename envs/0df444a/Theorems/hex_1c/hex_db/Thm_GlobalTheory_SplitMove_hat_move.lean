-- Prove2me | Theorems.hex_1c.hex_db.Thm_GlobalTheory_SplitMove_hat_move
-- name    : GlobalTheory.SplitMove.hat_move
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T12:21:31.205662+00:00
-- url     : https://prove2.me/theorems/1cdb9ea4-0ea5-559a-a214-84022babce43
-- title:
--   Split Move: hat move
-- statement:
--   The Split Move construction uses the hat move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntSubIsLattice.lean#L194-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntSubIsLattice.lean#L194-L206

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_cb.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionSchrodingerModelFiniteIdempotent
import Definitions.hex_85.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualCHLat
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_93.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntSubIsLattice
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fa.hex_14.Thm_Formalism_L2_Ker_IntOff_hat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SplitMove
variable {D : D7}

theorem GlobalTheory.SplitMove.hat_move (V : HSp D) (g : GA D V) (N : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E))
    (hN : Moves V rfl g N) :
    (∀ z ∈ GlobalTheory.AdLat.hat D.host.F (intSub D V.rank : Set (Fin V.rank → D.host.E)),
      (finHom V g).1 *ᵥ z ∈ GlobalTheory.AdLat.hat D.host.F (N : Set (Fin V.rank → D.host.E))) ∧
    (∀ z ∈ GlobalTheory.AdLat.hat D.host.F (N : Set (Fin V.rank → D.host.E)),
      (finHom V g⁻¹).1 *ᵥ z ∈ GlobalTheory.AdLat.hat D.host.F (intSub D V.rank : Set (Fin V.rank → D.host.E))) := by sorry
