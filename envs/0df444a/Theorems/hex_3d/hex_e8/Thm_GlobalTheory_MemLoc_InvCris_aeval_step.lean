-- Prove2me | Theorems.hex_3d.hex_e8.Thm_GlobalTheory_MemLoc_InvCris_aeval_step
-- name    : GlobalTheory.MemLoc.InvCris.aeval_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T12:45:57.266699+00:00
-- url     : https://prove2.me/theorems/3de8fa94-c1b7-5f05-b1e1-57447b457341
-- title:
--   Inv Cris: aeval step
-- statement:
--   The Inv Cris construction uses the aeval step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GaloisInvariantsBcrisEqMaxUnramified.lean#L19-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GaloisInvariantsBcrisEqMaxUnramified.lean#L19-L37

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_3b.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRingsGaloisActionLawsFrobeniusCommStatement
import Definitions.hex_83.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRFiltrationLawsStatement
import Definitions.hex_86.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BcrisFrobeniusFixedFilZeroEqQpStatement
import Definitions.hex_11.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRGaloisInvariantsEqFinExtStatement
import Definitions.hex_f2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalPeriodRingsDataUnramifiedLawsStatement
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisInvariantsBcrisEqMaxUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc Polynomial
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.InvCris
variable {k Ω B D : Type} [Field k] [Field Ω] [Algebra k Ω] [CommRing B] [CommRing D]
  {U : IntermediateField k Ω} {ι : B →+* D} {O : Ω →+* D} {u : U →+* B} {φ : B →+* B} {σ : U →ₐ[k] U}

theorem GlobalTheory.MemLoc.InvCris.aeval_step [Nontrivial D] (hι : Function.Injective ι) (hu : ∀ c : U, ι (u c) = O c)
    (hφ : ∀ c : U, φ (u c) = u (σ c)) {b : B} {y y' : Ω} (hy : ι b = O y) (hy' : ι (φ b) = O y')
    (q : k[X]) (hq : aeval y q = 0) : aeval y' q = 0 := by sorry
