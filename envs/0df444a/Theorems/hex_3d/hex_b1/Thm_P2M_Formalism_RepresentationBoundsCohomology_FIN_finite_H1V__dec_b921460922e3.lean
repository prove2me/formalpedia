-- Prove2me | Theorems.hex_3d.hex_b1.Thm_P2M_Formalism_RepresentationBoundsCohomology_FIN_finite_H1V__dec_b921460922e3
-- name    : P2M_Formalism_RepresentationBoundsCohomology_FIN_finite_H1V__dec_b921460922e3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:07:04.387919+00:00
-- url     : https://prove2.me/theorems/3db19e5f-c62c-59ce-bd48-45a1a73814ea
-- title:
--   P2 M Formalism Representation Bounds Cohomology FIN finite H1 V  dec b921460922e3: P2 M Formalism Representation Bounds Cohomology FIN finite H1 V  dec b921460922e3
-- statement:
--   The P2 M Formalism Representation Bounds Cohomology FIN finite H1 V  dec b921460922e3 construction uses the P2 M Formalism Representation Bounds Cohomology FIN finite H1 V  dec b921460922e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealClassMaps/RealClassMapProofs/TheoremNFiveRealAllLiftThird.lean#L96-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealClassMaps/RealClassMapProofs/TheoremNFiveRealAllLiftThird.lean#L96-L129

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

theorem P2M_Formalism_RepresentationBoundsCohomology_FIN_finite_H1V__dec_b921460922e3 (ℓ : ℕ) [Fact ℓ.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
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
    (hO : PadicCoeff ℓ O) (hF : FracTop O) (hcyc : IsCycG ℓ ε) (hε : ∀ g, D.ε g = ε g) (hD : RealLat D) :
    Module.Finite (FractionRing O) (H1 D.ρT') := by sorry

alias «Formalism».«RepresentationBoundsCohomology».«FIN».«finite_H1V'_dec» := P2M_Formalism_RepresentationBoundsCohomology_FIN_finite_H1V__dec_b921460922e3
