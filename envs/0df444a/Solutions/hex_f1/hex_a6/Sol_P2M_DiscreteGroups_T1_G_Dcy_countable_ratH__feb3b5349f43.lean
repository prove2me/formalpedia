-- Prove2me | solution 1 for P2M_DiscreteGroups_T1_G_Dcy_countable_ratH__feb3b5349f43
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:26:03.161873+00:00
-- url     : https://prove2.me/submissions/6da65359-c784-4ce2-b8a4-883acf0d7aad

import Definitions.hex_7d.hex_0b.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiVecExHolds
import Definitions.hex_6e.hex_bb.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiSeenA
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.all false
noncomputable section
open NumberField Matrix MeasureTheory Filter Set
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
open scoped ENNReal
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G DiscreteGroups.T1.G.Dcy
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem solution : Countable (ratH E n 0) := by
  haveI hE : Countable E :=
    Countable.of_equiv _ (Module.finBasis ℚ E).equivFun.toEquiv.symm
  haveI hM : ∀ k : ℕ, Countable (Matrix (Fin k) (Fin k) E) := fun k =>
    inferInstanceAs (Countable (Fin k → Fin k → E))
  haveI hG : ∀ k : ℕ, Countable (GL (Fin k) E) := fun k =>
    Function.Injective.countable (Units.val_injective (α := Matrix (Fin k) (Fin k) E))
  first
    | exact (MonoidHom.rangeRestrict_surjective _).countable
    | (unfold PositivityTheory.Rg.BcB.E.ratH
       exact (MonoidHom.rangeRestrict_surjective _).countable)
