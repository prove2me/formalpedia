-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitTwo.glQ_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:44:20.971407+00:00
-- url     : https://prove2.me/submissions/8b4d0855-c126-4da1-b5af-e0b4661c4a40

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_47.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_T2SpaceFiniteAdeleRingCmField
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitTwo
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {n : ℕ}
variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
variable (q : A ≃+* (B × B) × C) (hq : Continuous q) (hq' : Continuous q.symm)
namespace GlobalTheory.CompanionTheory.SplitTwo
theorem _root_.solution (g : GL (Fin n) A) : glQ q hq hq' g =
    ((GeneralLinearGroup.map (q₁ q) g, GeneralLinearGroup.map (q₂ q) g), GeneralLinearGroup.map (q₃ q) g) := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> exact Units.ext (by ext i j; rfl)
end GlobalTheory.CompanionTheory.SplitTwo
