-- Prove2me | Theorems.hex_21.hex_69.Thm_Formalism_RepresentationBoundsCohomology_FIN_finite_Hf_dec
-- name    : Formalism.RepresentationBoundsCohomology.FIN.finite_Hf_dec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:52:55.371133+00:00
-- url     : https://prove2.me/theorems/2169351c-8edd-58b8-a188-406b9daf1966
-- title:
--   FIN: finite Hf dec
-- statement:
--   The FIN construction uses the finite Hf dec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealClassMaps/RealClassMapProofs/TheoremNFiveRealAllLiftThird.lean#L131-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealClassMaps/RealClassMapProofs/TheoremNFiveRealAllLiftThird.lean#L131-L146

import Definitions.hex_03.hex_6f.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapLiftEveryThirdPlace
import Definitions.hex_4e.hex_b7.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_TopAll
import Definitions.hex_3c.hex_a8.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_TheoremNFiveRealAllLiftThird
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.FIN
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.JL Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JS Formalism.RepresentationBoundsCohomology.SplitClassesAll Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Formalism.RepresentationBoundsCohomology.T2
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop cupFG IsCycOn)

theorem Formalism.RepresentationBoundsCohomology.FIN.finite_Hf_dec (ℓ : ℕ) [Fact ℓ.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [TopologicalSpace O] [TopologicalSpace (FractionRing O)]
    [IsTopologicalAddGroup (FractionRing O)] [ContinuousSMul O (FractionRing O)]
    {VT VT' : Type}
    [AddCommGroup VT] [Module O VT] [TopologicalSpace VT] [IsTopologicalAddGroup VT]
    [ContinuousSMul O VT] [Module (FractionRing O) VT] [IsScalarTower O (FractionRing O) VT]
    [AddCommGroup VT'] [Module O VT'] [TopologicalSpace VT'] [IsTopologicalAddGroup VT']
    [ContinuousSMul O VT'] [Module (FractionRing O) VT'] [IsScalarTower O (FractionRing O) VT']
    {Ek Ω : Type} [Field Ek] [NumberField Ek] [Field Ω] [Algebra Ek Ω] [IsAlgClosure Ek Ω]
    (Aw : ValuationSubring Ω) (hp : Aw.valuation (ℓ : Ω) < 1)
    (D : LatData O (Aw.decompositionSubgroup Ek) VT VT') (ε : (Ω ≃ₐ[Ek] Ω) →* Oˣ)
    [Module (FractionRing O) (H1 D.ρT')] [IsScalarTower O (FractionRing O) (H1 D.ρT')]
    (hO : PadicCoeff ℓ O) (hF : FracTop O) (hcyc : IsCycG ℓ ε) (hε : ∀ g, D.ε g = ε g) (hD : RealLat D)
    (Hf : Submodule (FractionRing O) (H1 D.ρT')) : Module.Finite (FractionRing O) Hf := by sorry
