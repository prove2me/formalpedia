-- Prove2me | solution 1 for GlobalTheory.T.gramDet_joinedFamily_eq_pm_norm_difference
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:07:21.535798+00:00
-- url     : https://prove2.me/submissions/5595fd89-7bd1-44ed-9f72-ea3b304e825a

import Mathlib
import Definitions.hex_5d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramDetJoinedFamilyEqPmNormDifference
import Mathlib
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramDetJoinedFamilyEqPmNormDifferenceStatement
import Theorems.hex_70.hex_b1.Thm_GlobalTheory_GramDet_det_gram_sum_elim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
set_option maxHeartbeats 1000000
theorem solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) {r : ℕ} (f f' : Fin (r + 1) → V) (T T' : F) (hf : ∀ a b, H.h (f a) (f b) = if a = Fin.last r ∧ b = Fin.last r then -(algebraMap F E T) else 0) (hf' : ∀ a b, H.h (f' a) (f' b) = if a = Fin.last r ∧ b = Fin.last r then -(algebraMap F E T') else 0) (hD : IsUnit (H.Dl f f' (r + 1))), (H.gram (Sum.elim f f')).det = H.Gdet f f' T T' ∨ (H.gram (Sum.elim f f')).det = -H.Gdet f f' T T' := by
  first | exact @GlobalTheory.GramDet.det_gram_sum_elim | exact GlobalTheory.GramDet.det_gram_sum_elim | (intros; apply GlobalTheory.GramDet.det_gram_sum_elim <;> assumption)
