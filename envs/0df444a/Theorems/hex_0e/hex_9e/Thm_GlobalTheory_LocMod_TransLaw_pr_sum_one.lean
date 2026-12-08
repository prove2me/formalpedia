-- Prove2me | Theorems.hex_0e.hex_9e.Thm_GlobalTheory_LocMod_TransLaw_pr_sum_one
-- name    : GlobalTheory.LocMod.TransLaw.pr_sum_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:53:50.104689+00:00
-- url     : https://prove2.me/theorems/0e9e564b-6af9-5ce3-a15d-48b2b13eea98
-- title:
--   Trans Law: pr sum one
-- statement:
--   The Trans Law construction uses the pr sum one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalFlatMapTranslationLawsJacobiToBesselFree.lean#L146-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalFlatMapTranslationLawsJacobiToBesselFree.lean#L146-L155

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_a7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CmHostImaginaryGeneratorNeZero
import Definitions.hex_75.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFlatMapTranslationLawsJacobiToBesselFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LocMod
open GlobalTheory GlobalTheory.LocMod GlobalTheory.LocMod.TransLaw
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.LocMod.TransLaw.pr_sum_one {l m : ℕ} {M : Matrix (Fin l) (Fin m) D.host.E} {N : Matrix (Fin m) (Fin l) D.host.E}
    (h : M * N = 1) (i j : Fin l) : ∑ c, p.pr (M i c) * p.pr (N c j) = if i = j then 1 else 0 := by sorry
