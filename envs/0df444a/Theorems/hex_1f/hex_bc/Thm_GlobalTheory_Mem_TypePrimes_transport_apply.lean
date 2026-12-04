-- Prove2me | Theorems.hex_1f.hex_bc.Thm_GlobalTheory_Mem_TypePrimes_transport_apply
-- name    : GlobalTheory.Mem.TypePrimes.transport_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:02:20.712879+00:00
-- url     : https://prove2.me/theorems/1fbc299b-3822-5982-96da-a305472f66a7
-- title:
--   Type Primes: transport apply
-- statement:
--   The Type Primes construction uses the transport apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGLocIdGChiTied.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGLocIdGChiTied.lean#L20-L21

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_03.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmFieldSplitCompletelyPlaceStructure
import Definitions.hex_ae.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGLocIdGChiTied
import Theorems.hex_c2.hex_73.Thm_Formalism_HN_QuotientRealization_transport_apply
import Theorems.hex_cd.hex_6a.Thm_GlobalTheory_IdealTransport_transport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr
  GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TypePrimes

theorem GlobalTheory.Mem.TypePrimes.transport_apply {k k' : Type} [CommRing k] [CommRing k'] (e : k ≃+* k') (χ : MulChar k' ℂ) (a : k) :
    transport e χ a = χ (e a) := by sorry
