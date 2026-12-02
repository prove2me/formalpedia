-- Prove2me | Theorems.hex_30.hex_93.Thm_LateralTheory_EtaleFoundations_EvBasicPf_ev_pre
-- name    : LateralTheory.EtaleFoundations.EvBasicPf.ev_pre
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T16:15:24.930544+00:00
-- url     : https://prove2.me/theorems/30935fdb-a36f-552b-8444-4f6f339e5c1a
-- title:
--   Ev Basic Pf: ev pre
-- statement:
--   The Ev Basic Pf construction uses the ev pre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/PpEvBasicPf.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/PpEvBasicPf.lean#L39-L45

import Definitions.hex_84.hex_95.Def_Development_EtaleCohomology_TateTwists_EtaleSemilinearCohomologyOperationExistsOfEvalua
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
import Definitions.hex_ba.hex_51.Def_Development_EtaleCohomology_TateTwists_PpEvBasicPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.EvBasicPf
variable {R : Type} [CommRing R] {E : Spc} {I : Cx R} {n : ℤ}
open LateralTheory.KummerTheory.AW

theorem LateralTheory.EtaleFoundations.EvBasicPf.ev_pre {E' : Spc} (f : E' ⟶ E) (α : Cochain ((chains R).obj E) I n) (p : ℕ) (s : ℤ) (h : -(p : ℤ) + n = s)
    (U : Scheme.{0}) (x : Sx E' p U) :
    ev ((Cochain.ofHom ((chains R).map f)).comp α (zero_add n)) p s h U x = ev α p s h U (x.map f) := by sorry
