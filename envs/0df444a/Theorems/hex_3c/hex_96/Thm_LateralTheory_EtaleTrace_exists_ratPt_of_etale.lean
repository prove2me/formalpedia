-- Prove2me | Theorems.hex_3c.hex_96.Thm_LateralTheory_EtaleTrace_exists_ratPt_of_etale
-- name    : LateralTheory.EtaleTrace.exists_ratPt_of_etale
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:41:11.651963+00:00
-- url     : https://prove2.me/theorems/3c961a38-b00b-5d1f-ac2d-6ffd996203bc
-- title:
--   Etale Trace: exists rat Pt of etale
-- statement:
--   The Etale Trace construction uses the exists rat Pt of etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/PtCovPf.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/PtCovPf.lean#L10-L19

import Definitions.hex_40.hex_56.Def_Development_EtaleCohomology_EtaleTrace_EtaleTateTwistSectionConstantOnPointsOfConnected
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Definitions.hex_21.hex_ac.Def_Development_EtaleCohomology_EtaleTrace_PtCovPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.EtaleTrace

theorem LateralTheory.EtaleTrace.exists_ratPt_of_etale (k : Type) [Field k] [IsAlgClosed k] {X : Scheme.{0}} (p : X ⟶ S k)
    (hp : IsProper p) {U : Scheme.{0}} (f : U ⟶ X) [Etale f] (x : U) :
    ∃ w : S k ⟶ U, w ≫ f ≫ p = 𝟙 _ := by sorry
