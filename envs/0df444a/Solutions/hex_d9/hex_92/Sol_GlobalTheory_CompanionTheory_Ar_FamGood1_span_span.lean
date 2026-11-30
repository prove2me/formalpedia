-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FamGood1.span_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:42:24.120823+00:00
-- url     : https://prove2.me/submissions/f6e23737-6be0-490d-839b-78946cb5df88

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_07.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XFlattenMany
import Definitions.hex_38.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandOfQuot
import Definitions.hex_49.hex_fd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XChartNoethFrac
import Definitions.hex_d7.hex_87.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyModelFacts
import Theorems.hex_93.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_FamGood1_span_le
import Theorems.hex_fe.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_FamGood1_span_stable
import Theorems.hex_c8.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeBC_mem_spanOver_of_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FamGood1
open GlobalTheory.CompanionTheory.Ar.Num.LocFreeBC
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω)
  {E E' : Type} [AddCommGroup E] [Module Ω E] [AddCommGroup E'] [Module Ω E']
namespace GlobalTheory.CompanionTheory.Ar.FamGood1
theorem _root_.solution {R' : Subalgebra o Ω} (h : R ≤ R') (S : Set E) :
    spanOver R' (spanOver R S : Set E) = spanOver R' S := by
  apply le_antisymm
  · exact span_le R' (span_stable R' _) fun e he =>
      span_le R (fun a ha => span_stable R' S a (h ha)) (fun _ h => mem_spanOver_of_mem R' h) he
  · exact span_le R' (span_stable R' _) fun e he =>
      mem_spanOver_of_mem R' (mem_spanOver_of_mem R he)
end GlobalTheory.CompanionTheory.Ar.FamGood1
