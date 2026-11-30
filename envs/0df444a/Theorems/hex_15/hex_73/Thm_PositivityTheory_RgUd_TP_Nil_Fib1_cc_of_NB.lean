-- Prove2me | Theorems.hex_15.hex_73.Thm_PositivityTheory_RgUd_TP_Nil_Fib1_cc_of_NB
-- name    : PositivityTheory.RgUd.TP.Nil.Fib1.cc_of_NB
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:51:05.45213+00:00
-- url     : https://prove2.me/theorems/15736cc5-540b-50a6-b951-35c7150cf227
-- title:
--   Fib1: cc of NB
-- statement:
--   The Fib1 construction uses the cc of NB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/IntegralPartFibres/ZpartUnique.lean#L111-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/IntegralPartFibres/ZpartUnique.lean#L111-L115

import Definitions.hex_08.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_IntegralPartFibres_Zpart
import Definitions.hex_85.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_CompactPowers_ExistsPowSmulMemOfIsCompact
import Definitions.hex_33.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_IntegralPartFibres_ZpartUnique
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open scoped Pointwise
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Fib1
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem PositivityTheory.RgUd.TP.Nil.Fib1.cc_of_NB {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)} (hZ : CR Z) {c m : Matrix (Fin n) (Fin n) k}
    (hc : c ∈ Z) (hm : m ∈ NB Z) : c + m ∈ CC Z ∧ zpart Z (c + m) = c := by sorry
