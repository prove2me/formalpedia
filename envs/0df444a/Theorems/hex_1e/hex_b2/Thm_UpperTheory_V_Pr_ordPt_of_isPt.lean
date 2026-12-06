-- Prove2me | Theorems.hex_1e.hex_b2.Thm_UpperTheory_V_Pr_ordPt_of_isPt
-- name    : UpperTheory.V.Pr.ordPt_of_isPt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T22:56:52.137482+00:00
-- url     : https://prove2.me/theorems/1eb21b27-6746-5deb-8a68-cb489f695560
-- title:
--   Pr: ord Pt of is Pt
-- statement:
--   The Pr construction uses the ord Pt of is Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/RestrictionToDecompositionGroup.lean#L61-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/RestrictionToDecompositionGroup.lean#L61-L96

import Definitions.hex_3e.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_RatTorsionFree
import Definitions.hex_33.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KisinCrTrivial
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_46.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsConj
import Definitions.hex_ce.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_RestrictionToDecompositionGroup
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Aut UpperTheory.V.Pr UpperTheory.V
open UpperTheory.V.Base

theorem UpperTheory.V.Pr.ordPt_of_isPt :
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] (c : Coef l) {N : ℕ} [NeZero N] (e : ℕ) (ψ : DirichletCharacter c.O N) (o₁ : ℕ), UnitaryThreeInertia.HostData l e ψ o₁ →
    ∀ (S : Finset UnitaryThreeInertia.Pl) (A : S → ValuationSubring Ω) (F : UnitaryThreeInertia.Frame c.O (Formalism.ConjugateSelfDual.G ℚ Ω) (UnitaryThreeInertia.Gam Ω S) S), UnitaryThreeInertia.IsHostFrame Ω c e ψ S A F →
    ∀ (σ g₁ : G ℚ Ω), toGS Ω _ σ = F.c → ∀ {R : Type} [CommRing R] [IsLocalRing R] [Algebra c.O R] (r : UnitaryThreeInertia.Gam Ω S →* GG 3 R), F.IsPt (toGS Ω _ g₁) r →
      OrdPt l (UnitaryThreeInertia.eta4 Ω) (Chr.Psi l e (Chr.dirG ℚ Ω ψ)) σ g₁ (A F.vl) (r.comp (toGS Ω _)) := by sorry
