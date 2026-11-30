-- Prove2me | Theorems.hex_22.hex_92.Thm_Formalism_MainNotions_LiftingTheory_lqa_lifts
-- name    : Formalism.MainNotions.LiftingTheory.lqa_lifts
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:19:24.533472+00:00
-- url     : https://prove2.me/theorems/2292459c-7fbc-5173-b07f-1988d67acafc
-- title:
--   Lifting Theory: lqa lifts
-- statement:
--   The Lifting Theory construction uses the lqa lifts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L4542-L4692
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L4542-L4692

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]
attribute [local instance] liftb_modZ liftb_towZO liftb_towZA lifta_towZ

theorem Formalism.MainNotions.LiftingTheory.lqa_lifts (W : LocWach PD LL O v n) (hp : PD.p = ℓ) (hA : CaseA W) (u : ℤ_[ℓ]ˣ)
    (hu : algebraMap ℤ_[ℓ] O (u : ℤ_[ℓ]) = ((W.χΓ W.gam : Oˣ) : O))
    (hv : PadicInt.valuation ((u : ℤ_[ℓ]) - 1) = 1) (h9 : P9π₀ W)
    {T₀ T₁ T₂ : LocLat G Qp LL O} (ι : LatHom T₀.L T₁.L) (π : LatHom T₁.L T₂.L)
    (Mi hi : ZMod n → ℕ)
    (g₀ : lifta_Good W T₀ (Mmax n Mi)) (g₁ : lifta_Good W T₁ (Mmax n Mi)) (c2 : IsCrys PD T₂.ρ)
    (hinj : Function.Injective (W.map ι)) (hπι : ∀ x, W.map π (W.map ι x) = 0)
    (hsat : ∀ x : W.DD T₀, W.map ι x ∈ W.N T₁ → x ∈ W.N T₀) (e : ℕ)
    (hses : IsSESLat (Qp := Qp) ι π) (hd : Formalism.MainNotions.DeltaInvariantLattices.p2d W ι π (Mmax n Mi))
    (d : O) (hd1 : d * (W.DelF.card : O) = 1) (hm0 : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T₀ W.π₀)
    (hCK : ∀ y ∈ W.NΔ T₂, ∃ x ∈ W.NΔ T₁, W.map π x = (PD.p ^ e : ℕ) • y)
    (c0 : IsCrys PD T₀.ρ) (hJ0 : JumpsLet W T₀ Mi hi) (hD : coreDss W) (jumps : Finset ℤ)
    (hj : jumpSet W T₀ (Mmax n Mi) (Mmax n hi) ⊆ jumps)
    (hC : lifta_Complete W T₀) (h6 : Formalism.MainNotions.DeltaInvariantLattices.wachSaturated W T₀) :
    ∀ y z : W.DD T₂, qp W ^ (Mmax n Mi) • y ∈ W.NΔ T₂ → (∃ m ∈ W.NΔ T₂, z = W.π₀ • m) →
      (y, z) ∈ W.divisibleCocycles T₂ →
      ∃ y₁ z₁ : W.DD T₁, qp W ^ (Mmax n Mi) • y₁ ∈ W.NΔ T₁ ∧ (∃ m ∈ W.NΔ T₁, z₁ = W.π₀ • m) ∧
        (y₁, z₁) ∈ W.divisibleCocycles T₁ ∧
        W.map π y₁ = (PD.p ^ (e + eUA PD.p (Mmax n Mi) (JSet jumps (Mmax n Mi))) : ℕ) • y ∧
        W.map π z₁ = (PD.p ^ (e + eUA PD.p (Mmax n Mi) (JSet jumps (Mmax n Mi))) : ℕ) • z := by sorry
