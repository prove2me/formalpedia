-- Prove2me | Theorems.hex_19.hex_40.Thm_GlobalTheory_ValCmp_rowGen_adjugate_genM
-- name    : GlobalTheory.ValCmp.rowGen_adjugate_genM
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:42:56.081993+00:00
-- url     : https://prove2.me/theorems/19403029-6fd9-557b-972d-92da8e8fc84e
-- title:
--   Val Cmp: row Gen adjugate gen M
-- statement:
--   The Val Cmp construction uses the row Gen adjugate gen M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CofactorTwistRelationRowDivSwap.lean#L41-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CofactorTwistRelationRowDivSwap.lean#L41-L55

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_6d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PosOkId
import Definitions.hex_05.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CofactorTwistRelationRowDivSwap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.GO GlobalTheory.ValCmp
noncomputable section
open GlobalTheory GlobalTheory.ValCmp

theorem GlobalTheory.ValCmp.rowGen_adjugate_genM (R : Type) [CommRing R] (n : ℕ) (a b : Fin n) (hab : a ≠ b) (t i : Fin n) :
    rowGen R (n := n) b a ((genM R n).adjugate t i) =
      Polynomial.C ((genM R n).adjugate t i) +
        (if i = b then -Polynomial.X * Polynomial.C ((genM R n).adjugate t a) else 0) := by sorry
