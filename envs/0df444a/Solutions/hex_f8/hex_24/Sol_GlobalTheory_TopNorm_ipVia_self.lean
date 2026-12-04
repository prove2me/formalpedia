-- Prove2me | solution 1 for GlobalTheory.TopNorm.ipVia_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T17:16:26.98427+00:00
-- url     : https://prove2.me/submissions/4dbc4dd0-7400-48a0-a5d3-6ea528a97d4e

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_31.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurOrthogonalityDimPairingEqInnerStatement
import Definitions.hex_79.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowLevelFormsSpanDefiniteMultiplicitySpaceStatement
import Definitions.hex_27.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HilbertInnerRowFormsEqLevelClassSumStatement
import Definitions.hex_7a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HilbertInnerLiftFormsEqBaseLevelHermitianStatement
import Definitions.hex_a8.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanLiftFormsBaseLevelEqHilbertImageStatement
import Definitions.hex_94.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassSumsEqPairingsTopChainLifts
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.TopNorm
namespace GlobalTheory.TopNorm
theorem _root_.solution {H N : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [AddCommGroup N] [Module ℂ N]
    (e : H →ₗ[ℂ] N) (he : Function.Injective e) (u v : H) : ipVia e (e u) (e v) = ⟪u, v⟫_ℂ := by
  unfold ipVia
  split_ifs with h
  · have h1 : h.1.choose = u := he h.1.choose_spec
    have h2 : h.2.choose = v := he h.2.choose_spec
    rw [h1, h2]
  · exact absurd ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ h
end GlobalTheory.TopNorm
