-- Prove2me | Theorems.hex_16.hex_3d.Thm_GlobalTheory_UPoinc_GSetup_exists_int_mul_mem
-- name    : GlobalTheory.UPoinc.GSetup.exists_int_mul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T23:29:52.398883+00:00
-- url     : https://prove2.me/theorems/163d6c89-2909-5eff-9dee-0582e147e690
-- title:
--   GSetup: exists int mul mem
-- statement:
--   The GSetup construction uses the exists int mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaSysUOver.lean#L100-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaSysUOver.lean#L100-L111

import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_37.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalModelNormalisationDedekind
import Definitions.hex_18.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticLevelAfterFiniteExtensionBase
import Definitions.hex_a6.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSystemSpreadOfLevelFractionField
import Definitions.hex_b9.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymplecticLevelBaseChangePolarisedAbelian
import Definitions.hex_05.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSysUOver
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_6e.hex_2d.Thm_GlobalTheory_IntMulMem_exists_int_mul_mem
import Theorems.hex_26.hex_e1.Thm_GlobalTheory_IntegralMultiples_exists_int_mul_mem
import Theorems.hex_72.hex_a4.Thm_GlobalTheory_SiegelComparison_exists_int_mul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical
noncomputable section
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.GSetup

theorem GlobalTheory.UPoinc.GSetup.exists_int_mul_mem {o F : Type} [CommRing o] [IsDomain o] [IsIntegrallyClosed o] [Field F] [NumberField F]
    [Algebra o F] [IsFractionRing o F] (y : F) : ∃ m : ℤ, m ≠ 0 ∧ ∃ a : o, algebraMap o F a = m * y := by sorry
