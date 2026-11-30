-- Prove2me | Theorems.hex_48.hex_9f.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_extDataOne_exists
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.Sh.extDataOne_exists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:30:07.995621+00:00
-- url     : https://prove2.me/theorems/489f73ff-84f1-5494-bfa9-635434e707d7
-- title:
--   Sh: ext Data One exists
-- statement:
--   The Sh construction uses the ext Data One exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExtDataOneMapSmulO.lean#L45-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExtDataOneMapSmulO.lean#L45-L223

import Definitions.hex_01.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusMemPullbackOfInvariant
import Definitions.hex_5e.hex_4d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExtDataOneMapSmulO
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.LiftingTheory Formalism.MainNotions.CrystallineLiftingInputs
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}

theorem Formalism.MainNotions.RamifiedCoefficientChains.Sh.extDataOne_exists [NeZero n] (W : LocWach PD LL O v n)
    (hH : Formalism.MainNotions.ElementDenominator.coreHerrExtΔ W) (hExt : liftb_HExt W) (hOne : liftb_HOne W)
    (hEx : ∀ (T₀ T₁ T₂ : LocLat G Qp LL O) (ι : LatHom T₀.L T₁.L) (π : LatHom T₁.L T₂.L),
      IsSESLat (Qp := Qp) (O := O) ι π → Function.Injective (W.map ι) ∧ Function.Surjective (W.map π) ∧
        ∀ x, W.map π x = 0 ↔ ∃ y, W.map ι y = x)
    (hdex : W.DelF.card = PD.p - 1 → ∃ d : O, d * (W.DelF.card : O) = 1)
    (h5 : Formalism.MainNotions.DeltaInvariantLattices.P5W W) (h6 : Formalism.MainNotions.DeltaInvariantLattices.WachSaturationExactness W) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W)
    (hA : CaseA W) (hζ : ∃ ζ : LL, IsPrimitiveRoot ζ PD.p)
    (hOd : ∃ _ : IsDomain O, IsDiscreteValuationRing O ∧ IsFractionRing O LL)
    (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ) (Mi hi : ZMod n → ℕ) (a N : ℕ)
    (hJY : ∀ (Y : LocLat G Qp LL O) (ι : LatHom T.L Y.L) (π : LatHom Y.L W.one.L),
      IsSESLat (Qp := Qp) (O := O) ι π → IsCrys PD Y.ρ → Formalism.MainNotions.DeltaInvariantLattices.JumpsLet W Y Mi hi)
    (hK : ∀ (Y : LocLat G Qp LL O) (ι : LatHom T.L Y.L) (π : LatHom Y.L W.one.L),
      IsSESLat (Qp := Qp) (O := O) ι π → IsCrys PD Y.ρ → ∀ i : ZMod n,
        Kills W π i (lp W N) ∧ Kills W π i (qp W ^ a))
    (c : G → T.V) (hc : c ∈ latticeFiniteCocycles PD T.L) :
    ∃ (y z : W.DD T) (μ ν : ZMod n → W.DD T) (h : (y, z) ∈ W.wachCocyclesDelta T) (hc' : c ∈ latticeCocycles T.L),
      W.clK T ⟨(y, z), h⟩ = Submodule.Quotient.mk (⟨c, hc'⟩ : ↥(latticeCocycles T.L)) ∧
        extDataOne_Rel W T Mi hi a N y z μ ν := by sorry
