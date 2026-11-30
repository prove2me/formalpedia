-- Prove2me | Theorems.hex_07.hex_8c.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_mem_dual_crdLat
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.mem_dual_crdLat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:48:09.214959+00:00
-- url     : https://prove2.me/theorems/078cb00b-b946-524b-940b-fb3b64b18ee6
-- title:
--   Trace Integrality: mem dual crd Lat
-- statement:
--   The Trace Integrality construction uses the mem dual crd Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/MemDualCrdLat.lean#L39-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/MemDualCrdLat.lean#L39-L47

import Mathlib
import Definitions.hex_e8.hex_73.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_GaloisCuspidalOfInput
import Definitions.hex_be.hex_63.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_ExistsFrameOfSig
import Definitions.hex_eb.hex_de.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ReductionSecondStep
import Definitions.hex_28.hex_fe.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TruncatedLatticeHolds
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_f8.hex_bf.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMuFrames
import Definitions.hex_75.hex_18.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_MemDualCrdLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.MainNotions.flipTwoThree Formalism.L2.Herm Formalism.L2.Geo.Def Formalism.L2.Geo.Def.G1
open Formalism.LFunctionChainParameters.slopeLatticeData (FinPl)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.mem_dual_crdLat (hc : CMData F E) (S : HSpace E) (L : Submodule (𝓞 E) S.V) (x : S.V) :
    crd S x ∈ Formalism.HermitianLatticesTheory.dual (Formalism.DivisionValues.hform S.gram) (crdLat S L) ↔ x ∈ dualSub S L := by sorry
