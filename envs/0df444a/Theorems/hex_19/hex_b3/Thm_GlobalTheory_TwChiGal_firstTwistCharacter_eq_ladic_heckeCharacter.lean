-- Prove2me | Theorems.hex_19.hex_b3.Thm_GlobalTheory_TwChiGal_firstTwistCharacter_eq_ladic_heckeCharacter
-- name    : GlobalTheory.TwChiGal.firstTwistCharacter_eq_ladic_heckeCharacter
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T22:56:30.185721+00:00
-- url     : https://prove2.me/theorems/19b34cf6-e635-5a00-a241-4883313f4824
-- title:
--   Tw Chi Gal: first Twist Character eq ladic hecke Character
-- statement:
--   The Tw Chi Gal construction uses the first Twist Character eq ladic hecke Character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FirstTwistCharacterEqLadicHeckeCharacter.lean#L18-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FirstTwistCharacterEqLadicHeckeCharacter.lean#L18-L53

import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_00.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetHypOfIsTripleOfGalHodge
import Definitions.hex_bd.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharsOfReading
import Definitions.hex_f2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormVEqAbsNorm
import Definitions.hex_75.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FirstTwistCharacterEqLadicHeckeCharacter
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_2f.hex_53.Thm_GlobalTheory_LiftsToDetOne_block

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.TwInputs GlobalTheory.SeriesTie NumberField IsDedekindDomain Polynomial
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwChiGal
open GlobalTheory.GalChar (IsGal toQ inQ block)

theorem GlobalTheory.TwChiGal.firstTwistCharacter_eq_ladic_heckeCharacter : ∀ (D : D7) (cf : CharFrame D) (chiD : Formalism.L2.NC.NChiData D), Formalism.L2.NC.NormalizedCharacterCompatibility D chiD → (∀ x, chiD.etaT.χ x = cf.eta.1 x) → (∀ (j : Fin D.R.m) x, (chiD.mu0 (j.1 + 1)).χ x = (cf.mu0 j).1 x) → (∀ s x, (chiD.del s).χ x = (cf.delAt (D.ntw.l s)).1 x) → ValLL0 D cf → ∀ (art : Neutral.B1.Ideles D.host.E →* GlobalTheory.HeckeGal.Gab D.host.E D.nd.Om), GlobalTheory.HeckeGal.IsGlobalArtin art → ∀ (i : D.ntw.Tw) (b : Bool) (ρ : GlobalTheory.Triple.Reading D.ntw i b) (j : Fin D.R.m), ∃ n, GlobalTheory.GalChar.IsGal art ρ.κ ρ.ι (GlobalTheory.Triple.blockChar cf (D.ntw.l i) j) n (D.ntw.chi1 i (j.1 + 1) b) := by sorry
