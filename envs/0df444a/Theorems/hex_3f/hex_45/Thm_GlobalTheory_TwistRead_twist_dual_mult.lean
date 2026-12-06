-- Prove2me | Theorems.hex_3f.hex_45.Thm_GlobalTheory_TwistRead_twist_dual_mult
-- name    : GlobalTheory.TwistRead.twist_dual_mult
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:46:32.126319+00:00
-- url     : https://prove2.me/theorems/3f45e0bd-2f2c-5bfe-95e4-90748700ae32
-- title:
--   Twist Read: twist dual mult
-- statement:
--   The Twist Read construction uses the twist dual mult property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalTwistDual.lean#L58-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalTwistDual.lean#L58-L153

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_5c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitsOfConjugatesMem
import Definitions.hex_f5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EmbeddingMapsIntoGoodExtension
import Definitions.hex_33.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnitOfSpan
import Definitions.hex_9b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LineOfSingleJump
import Definitions.hex_a2.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocChiEpsU
import Definitions.hex_ed.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepresentationHomFiniteDimensionalStatement
import Definitions.hex_b1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalTwistDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.TwistRead
set_option maxHeartbeats 1000000

theorem GlobalTheory.TwistRead.twist_dual_mult : ∀ (D : D7) (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)), LocTied (D.nd.l i) (D.loc (D.nd.l i)) (D.locA (D.nd.l i)) → ∀ (LL' : FinExt (D.nd.l i)) (h : (D.nbr i w hw).LL.1 ≤ LL'.1) (τ' : Br.Kw D.nbr i w hw →ₐ[ℚ_[D.nd.l i]] ↥LL'.1) (τ : D.host.E →+* Qbar (D.nd.l i)), (∀ x : D.host.E, τ x = ((τ' (Br.cEw D.nbr i w hw x) : ↥LL'.1) : Om (D.nd.l i))) → ∀ (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (x : D.nd.X i) (χ : GE D.nd →* GL (Fin 1) (D.nd.O i)) (c : ℤ), Continuous (fun g => rO D.nd i r x g) → (∀ g, (χ g : Matrix (Fin 1) (Fin 1) (D.nd.O i)) 0 0 = ((D.nd.chi i 1 g : (D.nd.O i)ˣ) : D.nd.O i)) → D.naut.IsdRW i (mapRep (iotaOQ D.nd D.naut i) (r x)) w → D.naut.IsdRW i (mapRep (iotaOQ D.nd D.naut i) χ) w → D.naut.jumpsW i (mapRep (iotaOQ D.nd D.naut i) χ) τ = {c} → IsDR (Br.PD D.loc D.nbr i w hw) (matRep (mapM (IntermediateField.inclusion h).toRingHom (Br.loc D.nbr i w hw (rTwO D.nd i r x)))) ∧ IsDR (Br.PD D.loc D.nbr i w hw) (matRep (mapM (IntermediateField.inclusion h).toRingHom (Br.loc D.nbr i w hw (rDuO D.nd i r x)))) ∧ ∀ a : ℤ, multV (Br.PD D.loc D.nbr i w hw) (matRep (mapM (IntermediateField.inclusion h).toRingHom (Br.loc D.nbr i w hw (rTwO D.nd i r x)))) τ' a = (((D.naut.jumpsW i (mapRep (iotaOQ D.nd D.naut i) (r x)) τ).count (a + c) : ℕ) : ℤ) ∧ multV (Br.PD D.loc D.nbr i w hw) (matRep (mapM (IntermediateField.inclusion h).toRingHom (Br.loc D.nbr i w hw (rDuO D.nd i r x)))) τ' a = (((D.naut.jumpsW i (mapRep (iotaOQ D.nd D.naut i) (r x)) τ).count (c - a - 1) : ℕ) : ℤ) := by sorry
