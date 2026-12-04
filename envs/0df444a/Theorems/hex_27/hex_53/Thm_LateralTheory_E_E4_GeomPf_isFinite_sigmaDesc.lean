-- Prove2me | Theorems.hex_27.hex_53.Thm_LateralTheory_E_E4_GeomPf_isFinite_sigmaDesc
-- name    : LateralTheory.E.E4.GeomPf.isFinite_sigmaDesc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:57:03.390484+00:00
-- url     : https://prove2.me/theorems/2753418e-40c0-5fb2-9344-96341f92d486
-- title:
--   Geom Pf: is Finite sigma Desc
-- statement:
--   The Geom Pf construction uses the is Finite sigma Desc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCompGeomPf.lean#L37-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCompGeomPf.lean#L37-L46

import Definitions.hex_d2.hex_3e.Def_Development_EtaleCohomology_EtaleSheaves_LeafCompPf
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_10.hex_b1.Def_Development_EtaleCohomology_EtaleSheaves_LeafCompGeomPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Topology TopologicalSpace
open LateralTheory LateralTheory.E LateralTheory.E.E4 LateralTheory.E.E4.GeomPf

theorem LateralTheory.E.E4.GeomPf.isFinite_sigmaDesc : ∀ (n : ℕ) (Z : Fin n → Scheme.{0}) {X : Scheme.{0}} (ι : ∀ j, Z j ⟶ X),
    (∀ j, IsFinite (ι j)) → IsFinite (Sigma.desc ι)
  := by sorry
