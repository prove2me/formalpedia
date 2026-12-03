-- Prove2me | Theorems.hex_3a.hex_ed.Thm_Formalism_RepresentationBoundsCohomology_SF_primOver3_of
-- name    : Formalism.RepresentationBoundsCohomology.SF.primOver3_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:33:39.359694+00:00
-- url     : https://prove2.me/theorems/3aed8955-a801-5acb-8487-fba3fe730b8c
-- title:
--   SF: prim Over3 of
-- statement:
--   The SF construction uses the prim Over3 of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealDisplaySplitting/RealDisplayProofs/GaloisThirdWithGenerator.lean#L179-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealDisplaySplitting/RealDisplayProofs/GaloisThirdWithGenerator.lean#L179-L193

import Definitions.hex_50.hex_09.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisThirdWithGenerator
import Definitions.hex_27.hex_b5.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisTheoremWithGenerator
import Definitions.hex_3c.hex_a8.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_TheoremNFiveRealAllLiftThird
import Definitions.hex_93.hex_22.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisThirdWithGenerator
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
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SF
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.JL Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JS Formalism.RepresentationBoundsCohomology.SplitClassesAll Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Formalism.RepresentationBoundsCohomology.T2 Formalism.RepresentationBoundsCohomology.FIN
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop cupFG IsCycOn)

theorem Formalism.RepresentationBoundsCohomology.SF.primOver3_of (ℓ : ℕ) [Fact ℓ.Prime] (O O' : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] (e : ℕ) {X d : Type}
    [Fintype d] [DecidableEq d] (Ek Ω : Type) [Field Ek] [NumberField Ek] [Field Ω] [Algebra Ek Ω]
    [IsAlgClosure Ek Ω] (T : Subalgebra O (X → O)) (r : (Ω ≃ₐ[Ek] Ω) →* (X → Matrix d d O))
    (π : X) (t : ℕ) (ht : 1 ≤ t) (bl : d → Fin (t + 1)) (χ₁ ε : (Ω ≃ₐ[Ek] Ω) →* Oˣ) (g₀ : (Ω ≃ₐ[Ek] Ω))
    (eB e₁ s : X → Matrix d d O) (h : PrimOver ℓ O O' e Ek Ω T r π t ht bl χ₁ ε g₀ eB e₁ s) :
    PrimOver3 ℓ O O' e Ek Ω T r π t ht bl χ₁ ε g₀ eB e₁ s := by sorry
