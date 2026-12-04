-- Prove2me | Theorems.hex_3b.hex_82.Thm_GlobalTheory_AuxiliarySplitPlace_exists_auxiliarySplitPlace_notMem_finset
-- name    : GlobalTheory.AuxiliarySplitPlace.exists_auxiliarySplitPlace_notMem_finset
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:10:42.625476+00:00
-- url     : https://prove2.me/theorems/3b824fcd-8ecc-527c-a14d-c537d28b7965
-- title:
--   Auxiliary Split Place: exists auxiliary Split Place not Mem finset
-- statement:
--   The Auxiliary Split Place construction uses the exists auxiliary Split Place not Mem finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAuxiliarySplitPlaceNotMemFinsetAlt.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAuxiliarySplitPlaceNotMemFinsetAlt.lean#L12-L14

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_66.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAuxiliarySplitPlaceNotMemFinsetAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AuxiliarySplitPlace

theorem GlobalTheory.AuxiliarySplitPlace.exists_auxiliarySplitPlace_notMem_finset : ∀ (D : D7) (V : HSp D) (S : Finset (HeightOneSpectrum (𝓞 D.host.F))),
    ∃ U : AuxiliaryPlaceHermitianSpace V, U.u ∉ S := by sorry
