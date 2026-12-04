-- Prove2me | Theorems.hex_04.hex_02.Thm_UpperTheory_V_WeylC_dmat_eq
-- name    : UpperTheory.V.WeylC.dmat_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:03:07.94761+00:00
-- url     : https://prove2.me/theorems/040291d5-bd25-5ffd-8ab6-e5d3a7117c0c
-- title:
--   Weyl C: dmat eq
-- statement:
--   The Weyl C construction uses the dmat eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WeylCharacterRegularity/AlgInfCharIff.lean#L49-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WeylCharacterRegularity/AlgInfCharIff.lean#L49-L49

import Mathlib
import Definitions.hex_33.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HasCohomology
import Definitions.hex_b7.hex_ab.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ProjectionCompact
import Definitions.hex_b9.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_AlgInfCharIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh
open UpperTheory UpperTheory.V UpperTheory.V.WeylC
variable {E : Type} [Field E] [NumberField E] {a : ℕ} {ι κ : Type}

theorem UpperTheory.V.WeylC.dmat_eq (Ξ : AlgRep E a) (X : Lie E a) : Ξ.dmat X = dOf Ξ.mat X := by sorry
