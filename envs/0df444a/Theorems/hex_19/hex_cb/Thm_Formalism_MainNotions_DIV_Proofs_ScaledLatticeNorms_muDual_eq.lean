-- Prove2me | Theorems.hex_19.hex_cb.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_muDual_eq
-- name    : Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.muDual_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:37:41.035674+00:00
-- url     : https://prove2.me/theorems/19cbdd7c-753d-5f75-9dc6-039c1e32c9b1
-- title:
--   Scaled Lattice Norms: mu Dual eq
-- statement:
--   The Scaled Lattice Norms construction uses the mu Dual eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/FamilyStatementOfScaledLemmas.lean#L308-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/FamilyStatementOfScaledLemmas.lean#L308-L329

import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_4e.hex_2e.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_ClosedPartStatementHolds
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
variable {K : Type} [Field K] [NumberField K] [StarRing K] [NumberField.IsTotallyComplex K]

theorem Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.muDual_eq (A : HLat K) (hX : ∀ v, IsUnit (A.X v).det) (hF : A.L.FG)
    (hS : Submodule.span K (A.L : Set A.V) = ⊤) (h0 : A.L ≠ ⊥) : A.muDual = - A.mu := by sorry
