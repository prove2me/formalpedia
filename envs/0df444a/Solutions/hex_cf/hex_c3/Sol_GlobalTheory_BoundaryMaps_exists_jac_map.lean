-- Prove2me | solution 1 for GlobalTheory.BoundaryMaps.exists_jac_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:33:37.892678+00:00
-- url     : https://prove2.me/submissions/786af22d-1a94-4ea1-ad45-d93a17ffd819

import Mathlib
import Definitions.hex_4d.hex_2c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_BoundaryVanishingPullback
import Definitions.hex_25.hex_0e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_OpenClosedSequences
import Definitions.hex_d5.hex_1e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IrreducibleTensorCharacter
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_33.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionContragredient
import Definitions.hex_75.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerEquivUpperSwap
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_a6.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIrreducibleSubquotient
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_7d.hex_a2.Thm_GlobalTheory_SmGL_IndDual_inductionContragredient
import Theorems.hex_0e.hex_6c.Thm_GlobalTheory_SmGL_InductionContragredient_nonempty_equiv
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL
open scoped TensorProduct
open GlobalTheory GlobalTheory.BoundaryMaps
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.BoundaryMaps
theorem _root_.solution {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)]
    [∀ a, DecidableEq (m a)] [Fintype n] [DecidableEq n] (e : (Σ a, m a) ≃ n)
    {ρ : Representation ℂ (Levi k m) W} (hρ : IsSmooth ρ) {π : Representation ℂ (GL n k) V}
    (hπ : IsSmooth π) (f : (parInd e ρ).IntertwiningMap (contra π)) (hf : f.toLinearMap ≠ 0) :
    ∃ φ : (jac e π).IntertwiningMap (contra ρ), φ.toLinearMap ≠ 0 := by
  obtain ⟨Φ⟩ := (IndDual.inductionContragredient k).nonempty_equiv e hρ
  let g := Φ.symm.toIntertwiningMap.comp (transpose hπ f)
  refine ⟨Model.evalOne e g, fun h => hf (LinearMap.ext fun x => Subtype.ext (LinearMap.ext fun v => ?_))⟩
  have h1 : g v = 0 := Subtype.ext (Subtype.ext (funext fun y => by
    have h2 : (g (π y v)).1.1 1 = 0 := LinearMap.congr_fun h (Submodule.Quotient.mk (π y v))
    rwa [g.isIntertwining, parInd_apply, one_mul] at h2))
  have h2 : transpose hπ f v = 0 := (map_eq_zero_iff Φ.symm Φ.symm.injective).1 h1
  exact LinearMap.congr_fun (congrArg Subtype.val h2) x
end GlobalTheory.BoundaryMaps
