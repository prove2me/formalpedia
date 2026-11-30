-- Prove2me | Theorems.hex_0c.hex_d5.Thm_PositivityTheory_RgUd_TP_Loc_Psplit_exists_clopens
-- name    : PositivityTheory.RgUd.TP.Loc.Psplit.exists_clopens
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:51:30.055291+00:00
-- url     : https://prove2.me/theorems/0cd57fef-3047-5310-915d-2fe06402a427
-- title:
--   Psplit: exists clopens
-- statement:
--   The Psplit construction uses the exists clopens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/LocalTraceForms/ExistsClopenSep.lean#L104-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/LocalTraceForms/ExistsClopenSep.lean#L104-L140

import Definitions.hex_29.hex_e2.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_LocChi
import Definitions.hex_4b.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ZNClosed
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
import Definitions.hex_a6.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_ExistsClopenSep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker Set
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Loc PositivityTheory.RgUd.TP.Loc.Psplit
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem PositivityTheory.RgUd.TP.Loc.Psplit.exists_clopens {m : ℕ} (F : Fin m → Set (Matrix (Fin n) (Fin n) k)) (hF : ∀ i, IsClosed (F i))
    (hd : ∀ i j, i ≠ j → Disjoint (F i) (F j)) :
    ∃ W : Fin m → Set (Matrix (Fin n) (Fin n) k), (∀ i, IsClopen (W i) ∧ F i ⊆ W i) ∧
      (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧ ∀ i j, i ≠ j → Disjoint (W i) (F j) := by sorry
