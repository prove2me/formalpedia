-- Prove2me | solution 1 for GlobalTheory.SignRenumber.renumber_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:18:48.831461+00:00
-- url     : https://prove2.me/submissions/989d4513-4cd9-46fb-9a00-bed0e5432168

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_c4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SignKeyTrueLtFalse
import Theorems.hex_89.hex_99.Thm_GlobalTheory_SignRenumber_signKey_injective
import Theorems.hex_bd.hex_21.Thm_GlobalTheory_SignRenumber_val_eq_rank
import Theorems.hex_01.hex_b5.Thm_GlobalTheory_SignRenumber_renumber_compat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SignRenumber
namespace GlobalTheory.SignRenumber
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) (a : Fin n) :
    (renumber ε a).val = (univ.filter (fun b => signKey ε b < signKey ε a)).card :=
  val_eq_rank (signKey ε) (signKey_injective ε) (renumber ε) (renumber_compat ε) a
end GlobalTheory.SignRenumber
