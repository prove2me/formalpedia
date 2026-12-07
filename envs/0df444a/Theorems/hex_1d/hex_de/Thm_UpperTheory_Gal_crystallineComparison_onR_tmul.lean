-- Prove2me | Theorems.hex_1d.hex_de.Thm_UpperTheory_Gal_crystallineComparison_onR_tmul
-- name    : UpperTheory.Gal.crystallineComparison.onR_tmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:05:07.765205+00:00
-- url     : https://prove2.me/theorems/1dde9ee7-bb74-51ac-8da0-6043d3222b20
-- title:
--   crystalline Comparison: on R tmul
-- statement:
--   The crystalline Comparison construction uses the on R tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/CommonModel.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/CommonModel.lean#L20-L21

import Mathlib
import Definitions.hex_57.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_GenericScale
import Definitions.hex_f3.hex_f0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_CommonModel
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.GalOfCusp TensorProduct Module
open UpperTheory UpperTheory.Gal UpperTheory.Gal.crystallineComparison

theorem UpperTheory.Gal.crystallineComparison.onR_tmul {F B : Type} (L : Type) [Field F] [Field L] [Algebra F L] [CommRing B] [Algebra F B] (s : B →ₐ[F] B) (x : L) (b : B) :
    onR L s (x ⊗ₜ[F] b) = x ⊗ₜ[F] s b := by sorry
