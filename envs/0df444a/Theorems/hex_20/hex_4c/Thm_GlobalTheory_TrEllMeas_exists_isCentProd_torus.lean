-- Prove2me | Theorems.hex_20.hex_4c.Thm_GlobalTheory_TrEllMeas_exists_isCentProd_torus
-- name    : GlobalTheory.TrEllMeas.exists_isCentProd_torus
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:45:18.44994+00:00
-- url     : https://prove2.me/theorems/204cab9d-e18b-5284-8bee-da87194bea7a
-- title:
--   Tr Ell Meas: exists is Cent Prod torus
-- statement:
--   The Tr Ell Meas construction uses the exists is Cent Prod torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCentralizerMeasuresFromUnitaryTorus.lean#L110-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCentralizerMeasuresFromUnitaryTorus.lean#L110-L170

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_db.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyUnitaryTorusOrbitalClassTrivialLocalStatement
import Definitions.hex_af.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianIsometryBaseChange
import Definitions.hex_b6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormClassesIffConjUnitaryTorusEllipticElements
import Definitions.hex_0f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTorusClassOfIrreducibleCharpolyUnitaryStatement
import Definitions.hex_00.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryTorusEquivCentralizerWithMeasureStatement
import Definitions.hex_f6.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCentralizerMeasuresFromUnitaryTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrEllMeas
open GlobalTheory.RestrMeas
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E)
variable [NumberField F] [NumberField E] {σ}

theorem GlobalTheory.TrEllMeas.exists_isCentProd_torus : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (r : ℕ) (P : PPol σ r) (J : Matrix (Fin r) (Fin r) E), IsHermND σ J → ∀ (L : Submodule (𝓞 E) (Fin r → E)) [Submodule.IsLattice E L], ∀ γ : GRat σ J, γ.1.1.charpoly = P.1 → ∀ dta dtf dt, IsTorusMeas P dta dtf dt → ∃ ea ef e, IsCentProd L (ratEmb σ J γ) ea ef e ∧ (∃ 𝓣, IsFundamentalDomain ((ratPts σ J).subgroupOf (cent (ratEmb σ J γ))) 𝓣 e ∧ e 𝓣 = torVol P dt) ∧ (∀ (v : HeightOneSpectrum (𝓞 F)) (x : plusUnits P (Fv F v)) (φ : ((Fv F v) ⊗[F] Fld P) ≃ₗ[(Fv F v) ⊗[F] E] (Fin r → (Fv F v) ⊗[F] E)) (h : IsIsom P (Fv F v) J x.1.1 φ), gam h = proj σ J v (ratEmb σ J γ) → ∀ μ f c, HasOrbInt μ (gam h) (centMeas h (dtf v)) f c ↔ HasOrbInt μ (proj σ J v (ratEmb σ J γ)) (ef v) f c) ∧ ∀ (w : InfinitePlace F) (x : plusUnits P w.Completion) (φ : (w.Completion ⊗[F] Fld P) ≃ₗ[w.Completion ⊗[F] E] (Fin r → w.Completion ⊗[F] E)) (h : IsIsom P w.Completion J x.1.1 φ), gam h = projArch σ J w (ratEmb σ J γ) → ∀ μ f c, HasOrbInt μ (gam h) (centMeas h (dta w)) f c ↔ HasOrbInt μ (projArch σ J w (ratEmb σ J γ)) (ea w) f c := by sorry
