-- Prove2me | Theorems.hex_05.hex_ff.Thm_GlobalTheory_Henselisation_EtNbhd_trans_algebraMap_eq_of_pt
-- name    : GlobalTheory.Henselisation.EtNbhd.trans_algebraMap_eq_of_pt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:45:36.053268+00:00
-- url     : https://prove2.me/theorems/05fffde5-5c5f-5edd-9043-9161f4fb12c9
-- title:
--   Et Nbhd: trans algebra Map eq of pt
-- statement:
--   The Et Nbhd construction uses the trans algebra Map eq of pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointedEtaleNbhdTransitionMapDirectedSystem.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointedEtaleNbhdTransitionMapDirectedSystem.lean#L26-L31

import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_ab.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveResidueCompEtaleHenselian
import Definitions.hex_dc.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointedEtaleNbhdTransitionMapDirectedSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Henselisation
open GlobalTheory GlobalTheory.Henselisation GlobalTheory.Henselisation.EtNbhd
variable {R : Type} [CommRing R] [IsLocalRing R]

theorem GlobalTheory.Henselisation.EtNbhd.trans_algebraMap_eq_of_pt {i j : EtNbhd R} (h : i ≤ j) (φ : i.A →ₐ[R] j.A)
    (hφ : j.pt.comp φ = i.pt) (a : i.A) :
    trans h (algebraMap i.A i.B a) = algebraMap j.A j.B (φ a) := by sorry
