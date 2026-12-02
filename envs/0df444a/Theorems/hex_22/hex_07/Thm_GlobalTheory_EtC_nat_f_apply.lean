-- Prove2me | Theorems.hex_22.hex_07.Thm_GlobalTheory_EtC_nat_f_apply
-- name    : GlobalTheory.EtC.nat_f_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:24:56.22315+00:00
-- url     : https://prove2.me/theorems/22070e5e-08b4-5574-9387-ce918892e2ad
-- title:
--   Et C: nat f apply
-- statement:
--   The Et C construction uses the nat f apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FilteredColimitCohomologyTransportQuasiIso.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FilteredColimitCohomologyTransportQuasiIso.lean#L11-L14

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_53.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FilteredColimitCohomologyTransportQuasiIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.nat_f_apply {N M : CommRingCat.{0} ⥤ AbCx} (ε : N ⟶ M) {A B : CommRingCat.{0}} (g : A ⟶ B) (n : ℤ)
    (x : (N.obj A).X n) : (ε.app B).f n ((N.map g).f n x) = (M.map g).f n ((ε.app A).f n x) := by sorry
