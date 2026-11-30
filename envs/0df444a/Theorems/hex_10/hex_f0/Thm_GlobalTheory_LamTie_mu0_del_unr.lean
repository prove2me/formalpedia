-- Prove2me | Theorems.hex_10.hex_f0.Thm_GlobalTheory_LamTie_mu0_del_unr
-- name    : GlobalTheory.LamTie.mu0_del_unr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:25:02.073544+00:00
-- url     : https://prove2.me/theorems/10f0b1b5-4d88-5e80-914a-7c10ca5d45c6
-- title:
--   Lam Tie: mu0 del unr
-- statement:
--   The Lam Tie construction uses the mu0 del unr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LamConductorExponent.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LamConductorExponent.lean#L17-L24

import Mathlib
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_c0.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConductorExponentAtPlaces
import Definitions.hex_af.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelLeOfLe
import Definitions.hex_8e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LamConductorExponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.CMVal GlobalTheory.ToricDenom GlobalTheory.LamTie
open GlobalTheory GlobalTheory.LamTie

theorem GlobalTheory.LamTie.mu0_del_unr {D : D7} (C : CharFrame D) (l : ℕ) (j : Fin D.R.m) (w : HeightOneSpectrum (𝓞 D.host.E))
    (hw : ¬ Over4 D.host w) : (C.mu0 j * C.delAt l).UnrAt w := by sorry
