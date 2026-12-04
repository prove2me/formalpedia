-- Prove2me | Theorems.hex_2d.hex_26.Thm_GlobalTheory_PDiv_isHopfIdeal_kerIdeal_of_bialgHom
-- name    : GlobalTheory.PDiv.isHopfIdeal_kerIdeal_of_bialgHom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T13:01:53.990035+00:00
-- url     : https://prove2.me/theorems/2d2653db-aca1-5d54-ac14-4465b1f09d33
-- title:
--   PDiv: is Hopf Ideal ker Ideal of bialg Hom
-- statement:
--   The PDiv construction uses the is Hopf Ideal ker Ideal of bialg Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHopfIdealKerIdealOfBialgHom.lean#L13-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHopfIdealKerIdealOfBialgHom.lean#L13-L48

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteAlgebrasOverHenselianAndComplete
import Definitions.hex_ae.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHopfIdealKerIdealOfBialgHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PDiv

theorem GlobalTheory.PDiv.isHopfIdeal_kerIdeal_of_bialgHom (k A B : Type) [CommRing k] [CommRing A] [CommRing B]
    [HopfAlgebra k A] [HopfAlgebra k B] (f : B →ₐc[k] A) : (kerIdeal f).IsHopfIdeal k := by sorry
