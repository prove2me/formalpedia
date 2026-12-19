-- Prove2me | Theorems.hex_29.hex_ac.Thm_UpperTheory_V_Pr_exists_nrep3
-- name    : UpperTheory.V.Pr.exists_nrep3
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T12:57:06.588418+00:00
-- url     : https://prove2.me/theorems/29acc812-2a95-5841-8d32-5057157808cf
-- title:
--   Pr: exists nrep3
-- statement:
--   The Pr construction uses the exists nrep3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/ExistsNrep3.lean#L271-L443
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/ExistsNrep3.lean#L271-L443

import Definitions.hex_3e.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_RatTorsionFree
import Definitions.hex_c5.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_HostFrameEx
import Definitions.hex_85.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_PropagationTheoremGL2
import Definitions.hex_21.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_MatGstar
import Definitions.hex_d1.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ExistsNrep3
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_93.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_p0
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Aut UpperTheory.V.Pr UpperTheory.V
open Matrix
open scoped Pointwise

theorem UpperTheory.V.Pr.exists_nrep3 :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] {η : G ℚ Ω →* ℤˣ} {Ψ : G ℚ Ω →* Oˣ} {σ g₁ : G ℚ Ω} {B : ValuationSubring Ω} {M : ℕ}
      {L : Type} [Field L] [NumberField L] [Algebra L Ω] {Φ : Fr.Frame l (ResidueField O)} (k : GalLink η Ψ σ g₁ B M L Φ) [CharP (ResidueField O) l] {C₀ : ℕ}, Φ.Ok C₀ → l ∣ M → σ * σ = 1 →
    ∀ {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] [Algebra O A] [IsLocalHom (algebraMap O A)] (r : G ℚ Ω →* GG 3 A), OrdPt l η Ψ σ g₁ B r → ∃ ρ : Fr.NRep Φ 3 A, IsLiftA O ρ ∧ (∀ s : G L Ω, ρ.r (k.p0 s) = (r (Base.galEmb ℚ L Ω s)).mat) ∧
      ∀ v i, ∀ g ∈ Φ.Iv v, (ρ.ψ v i g : A) = algebraMap O A (UnitaryThreeInertia.psi Ψ i (k.j v g)) := by sorry
