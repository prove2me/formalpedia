-- Prove2me | solution 2 for Formalism.L2.FormalSeriesBounds.subst_linS_C
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:11:22.602523+00:00
-- url     : https://prove2.me/submissions/334fd5e3-fd98-48bf-8d06-6a763b787be4

import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_df.hex_df.Def_Formalism_FrobeniusBaseCase_BaseCaseFalseGeneral
import Definitions.hex_ea.hex_fe.Def_Formalism_LocalToGlobal_CharacterGerms_LemmaMLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open MvPowerSeries
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.BaseCaseIdentities (OrdGE NoConst)
variable {C : Type*} [Field C] {σ τ : Type*} [Fintype τ]
theorem solution [Finite σ] (M : τ → σ → C) (r : C) :
    subst (linS M) (MvPowerSeries.C r : MvPowerSeries σ C) = MvPowerSeries.C r := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
