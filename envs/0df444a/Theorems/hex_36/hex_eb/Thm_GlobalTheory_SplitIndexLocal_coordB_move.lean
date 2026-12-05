-- Prove2me | Theorems.hex_36.hex_eb.Thm_GlobalTheory_SplitIndexLocal_coordB_move
-- name    : GlobalTheory.SplitIndexLocal.coordB_move
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:15:12.766214+00:00
-- url     : https://prove2.me/theorems/36eba0ab-c3e0-5675-a5a9-2a2cb5935604
-- title:
--   Split Index Local: coord B move
-- statement:
--   The Split Index Local construction uses the coord B move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LatticeIndexSplitPlaceEqProductLocal.lean#L196-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LatticeIndexSplitPlaceEqProductLocal.lean#L196-L200

import Mathlib
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_25.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialIffGIntOfSuppAtSplit
import Definitions.hex_89.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMulInv
import Definitions.hex_39.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeIndexSplitPlaceEqProductLocal
import Theorems.hex_e7.hex_5d.Thm_GlobalTheory_AdelicLatMove_gram_mul_inv
import Theorems.hex_58.hex_ea.Thm_GlobalTheory_AdelicLatMove_mt_mul
import Theorems.hex_87.hex_fb.Thm_GlobalTheory_AdelicLatMove_mt_one
import Theorems.hex_bc.hex_89.Thm_GlobalTheory_OrientedAdjoint_gram_mul_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta IsDedekindDomain NumberField Matrix GlobalTheory.SplitHecke GlobalTheory.RawLift
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.SplitIndexLocal
open GlobalTheory.SplitHecke.Stab
open GlobalTheory.AdelicLatMove (mt_mul mt_one gram_mul_inv)
variable {D : D7} {e : AE D} {v : HeightOneSpectrum (𝓞 D.host.F)} {π : AE D →+* Fv D.host.F v} {W : HSp D}
  {β : GL (Fin W.rank) (Fv D.host.F v)}

theorem GlobalTheory.SplitIndexLocal.coordB_move (g' : GA D W) (y : Fin W.rank → AE D) :
    coordB W π β (mt W g' *ᵥ y) = coordB W π β y ᵥ* (rho W π β g'⁻¹).1 := by sorry
