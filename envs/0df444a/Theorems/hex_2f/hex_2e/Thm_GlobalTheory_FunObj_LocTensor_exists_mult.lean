-- Prove2me | Theorems.hex_2f.hex_2e.Thm_GlobalTheory_FunObj_LocTensor_exists_mult
-- name    : GlobalTheory.FunObj.LocTensor.exists_mult
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:02:24.133816+00:00
-- url     : https://prove2.me/theorems/2f2e0190-da4e-5877-9734-c81d7f3dae43
-- title:
--   Loc Tensor: exists mult
-- statement:
--   The Loc Tensor construction uses the exists mult property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHasLocalSmall.lean#L172-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHasLocalSmall.lean#L172-L214

import Mathlib
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Definitions.hex_9b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHasLocalSmall
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.LocTensor
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV ValuativeRel GlobalTheory.PlaceModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7}
variable {S T : HSp D} {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
  {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}

theorem GlobalTheory.FunObj.LocTensor.exists_mult (hS : Submodule.IsLattice D.host.E ΛS) (hT : Submodule.IsLattice D.host.E ΛT) {e : AE D}
    {P : Finset (Pl D.host.E)} (he : IsIdemSum e P) (β : GL (Fin T.rank) (Formalism.IndefR.Lev.EAf D))
    (β' : GL (Fin S.rank) (Formalism.IndefR.Lev.EAf D)) (n : Pl D.host.E → ℕ) : ∃ k : ℕ, 0 < k ∧
      (∀ u ∈ latO S T ΛS ΛT fun _ => True, ∀ w ∈ P, GivenAdm.CongM (unifAt w ^ n w) (locM β β' w (k • u))) ∧
      ∀ x : WO S T, IsHalf e x → (∀ w ∈ P, ∀ i j, locM β β' w x i j ∈ 𝒪[Kw w]) → k • x ∈ latO S T ΛS ΛT fun _ => True := by sorry
