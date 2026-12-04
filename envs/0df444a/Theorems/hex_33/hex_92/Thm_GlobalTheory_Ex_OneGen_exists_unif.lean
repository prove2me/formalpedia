-- Prove2me | Theorems.hex_33.hex_92.Thm_GlobalTheory_Ex_OneGen_exists_unif
-- name    : GlobalTheory.Ex.OneGen.exists_unif
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:45:38.466482+00:00
-- url     : https://prove2.me/theorems/3392d1f6-0fde-5fd9-bf36-4877d3b3f4d6
-- title:
--   One Gen: exists unif
-- statement:
--   The One Gen construction uses the exists unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSinglePolarisationGeneratorAllTraits.lean#L208-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSinglePolarisationGeneratorAllTraits.lean#L208-L228

import Mathlib
import Definitions.hex_dc.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRigidificationPullbackCompatibleIso
import Definitions.hex_9b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLocalBasisAlong
import Definitions.hex_70.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExtendedArcUAdicUniformisationOfArcData
import Definitions.hex_2d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdicBaseEmbedsValuationAlgebraicClosure
import Definitions.hex_91.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniversalSectionBasisPolarisedFibreStatement
import Definitions.hex_4a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNzOfPolAtStatement
import Definitions.hex_ed.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyUniformisationTraitInAbelianLocusStatement
import Definitions.hex_20.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GeneratingSectionFiniteExtNormalDomainIsBasisStatement
import Definitions.hex_42.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteNormalAdjoinAlgebraicStatement
import Definitions.hex_37.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValuationOverFiniteDvrExtensionStatement
import Definitions.hex_78.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGeneratorThetaConstantsOverAlgClosedExtensStatement
import Definitions.hex_59.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantsAtUniformisedTraitStatement
import Definitions.hex_ad.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSinglePolarisationGeneratorAllTraits
import Theorems.hex_9d.hex_8b.Thm_GlobalTheory_PrimeUnif_exists_unif

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.ThetaPtMove GlobalTheory.ConstFam
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.OneGen

theorem GlobalTheory.Ex.OneGen.exists_unif (hU : GlobalTheory.LN.UDvrSt) {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
    {l : Geo.Tor.Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} (Y : Model Xo c β)
    {O' : Type} [CommRing O'] [IsDomain O'] {b : O →+* O'} {a : ArcIn D l β O' b} {R₁ : Type} [CommRing R₁] [IsDomain R₁]
    {g : PowerSeries O' →+* R₁} {y₁ : Sp (FractionRing R₁) ⟶ Xo.XF c} (hT : GlobalTheory.LN.TraitData Y a g y₁)
    {W : Type} [CommRing W] [IsDomain W] [IsLocalRing W] (hW : GlobalTheory.LN.CDvr W) (ψ : R₁ →+* W)
    (gam : FractionRing R₁ →+* FractionRing W) (hg : ∀ r, gam (algebraMap R₁ _ r) = algebraMap W _ (ψ r))
    (χ : Sp W ⟶ Y.X) (hχ : spMap gam ≫ y₁ ≫ Y.j = jK W ≫ χ) :
    (∃ (t₁ : SAB H (Sp W)) (_ : SABMap t₁ Y.t χ), GlobalTheory.LN.PolAt t₁ (jK W)) ∧
    ∃ (W' : Type) (_ : CommRing W') (_ : IsDomain W') (_ : IsLocalRing W')
      (io : W →+* W'), GlobalTheory.LN.CDvr W' ∧ Function.Injective io ∧ io.Finite ∧ ∃ (t' : SAB H (Sp W'))
      (_ : SABMap t' Y.t (spMap io ≫ χ)), Nonempty (PELUnif (maximalIdeal W') t') := by sorry
