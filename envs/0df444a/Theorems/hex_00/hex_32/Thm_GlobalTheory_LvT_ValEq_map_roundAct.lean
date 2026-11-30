-- Prove2me | Theorems.hex_00.hex_32.Thm_GlobalTheory_LvT_ValEq_map_roundAct
-- name    : GlobalTheory.LvT.ValEq.map_roundAct
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:42:37.188126+00:00
-- url     : https://prove2.me/theorems/003276af-1562-551d-89ad-39cbc9bcdb77
-- title:
--   Val Eq: map round Act
-- statement:
--   The Val Eq construction uses the map round Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValueLatticeAddSubgroupSmulMoveLaws.lean#L158-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValueLatticeAddSubgroupSmulMoveLaws.lean#L158-L171

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_f2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValueLatticeAddSubgroupSmulMoveLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.ValEq
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
open Formalism.UG.P

theorem GlobalTheory.LvT.ValEq.map_roundAct {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ} (l : DomWeight n) (g : GL (Fin n) R)
    (f : MvPolynomial (Fin n × Fin n) R) :
    MvPolynomial.map φ (roundAct R n l g f) =
      roundAct S n l (Matrix.GeneralLinearGroup.map φ g) (MvPolynomial.map φ f) := by sorry
