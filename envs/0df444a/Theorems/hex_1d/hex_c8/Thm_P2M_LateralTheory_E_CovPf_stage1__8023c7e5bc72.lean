-- Prove2me | Theorems.hex_1d.hex_c8.Thm_P2M_LateralTheory_E_CovPf_stage1__8023c7e5bc72
-- name    : P2M_LateralTheory_E_CovPf_stage1__8023c7e5bc72
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:53:48.47775+00:00
-- url     : https://prove2.me/theorems/1dc833bd-b9de-5e23-8b0e-c2d6f4e1ff2c
-- title:
--   P2 M Lateral Theory E Cov Pf stage1  8023c7e5bc72: P2 M Lateral Theory E Cov Pf stage1  8023c7e5bc72
-- statement:
--   The P2 M Lateral Theory E Cov Pf stage1  8023c7e5bc72 construction uses the P2 M Lateral Theory E Cov Pf stage1  8023c7e5bc72 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AicschOfImm.lean#L108-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AicschOfImm.lean#L108-L117

import Definitions.hex_57.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_AICAcycPf
import Definitions.hex_89.hex_09.Def_Development_EtaleCohomology_EtaleSheaves_AicschOfImm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut
open LateralTheory LateralTheory.E LateralTheory.E.CovPf
variable {Z : Scheme.{0}} (Q : Set Z → Prop) (hE : Q ∅) (hB : ∀ A : Z.Opens, IsAffineOpen A → Q A)
  (hS : ∀ {s t : Set Z}, IsOpen s → IsOpen t → Q s → Q t → Q (s ∩ t) → Q (s ∪ t))
include hE hB hS

theorem P2M_LateralTheory_E_CovPf_stage1__8023c7e5bc72 (A : Z.Opens) (hA : IsAffineOpen A) (S : Set Z) (hSo : IsOpen S) (hSc : IsCompact S)
    (hSA : S ⊆ A) : Q S := by sorry

alias «LateralTheory».«E».«CovPf».«stage1'» := P2M_LateralTheory_E_CovPf_stage1__8023c7e5bc72
