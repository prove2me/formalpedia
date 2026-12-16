-- Prove2me | Theorems.hex_32.hex_32.Thm_GlobalTheory_ThetaDedekind_mem_range_j_of_maximal
-- name    : GlobalTheory.ThetaDedekind.mem_range_j_of_maximal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:20:51.329491+00:00
-- url     : https://prove2.me/theorems/323277d8-c5a7-521e-8a8b-2dc2a7786964
-- title:
--   Theta Dedekind: mem range j of maximal
-- statement:
--   The Theta Dedekind construction uses the mem range j of maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharZeroEssFiniteTypeStalk.lean#L44-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharZeroEssFiniteTypeStalk.lean#L44-L61

import Mathlib
import Definitions.hex_25.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasFibrewiseNonvanishingThetaSectionOfSmoothMode
import Definitions.hex_1c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletionIsDomainAndIsIntegrallyClosed
import Definitions.hex_fd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteResidueFieldOfIsClosedOfLocallyOfFiniteTyp
import Definitions.hex_bc.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushforwardPolarisationBundleInvertibleOnModel
import Definitions.hex_fd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartDenseProOpen
import Definitions.hex_71.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoOfDensePartOfIsIntegral
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsChartOfIsLocalRing
import Definitions.hex_d6.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharZeroEssFiniteTypeStalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CategoryTheory Limits IsLocalRing
open GlobalTheory GlobalTheory.ThetaDedekind
open GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.ThetaNormal
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}

theorem GlobalTheory.ThetaDedekind.mem_range_j_of_maximal (hβ : IsDedFrac β) (Z : Model Xo c β) (P : Z.X) (hP : ∀ q : Z.X, q ⤳ P → q = P) :
    P ∈ Set.range Z.j := by sorry
