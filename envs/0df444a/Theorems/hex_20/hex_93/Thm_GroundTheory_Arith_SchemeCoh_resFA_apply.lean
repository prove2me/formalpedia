-- Prove2me | Theorems.hex_20.hex_93.Thm_GroundTheory_Arith_SchemeCoh_resFA_apply
-- name    : GroundTheory.Arith.SchemeCoh.resFA_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:38:38.004825+00:00
-- url     : https://prove2.me/theorems/2093ffc6-9f89-559d-a698-509212a187dc
-- title:
--   Scheme Coh: res FA apply
-- statement:
--   The Scheme Coh construction uses the res FA apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ReesNatural.lean#L67-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ReesNatural.lean#L67-L67

import Mathlib
import Definitions.hex_a3.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesSheaf
import Definitions.hex_48.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesNatural
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Limits Opposite
universe u
noncomputable section
variable {A : Type u} [CommRing A] {I : Ideal A} {X : Scheme.{u}} [X.Over (Spec (.of A))]
  {F : X.Modules} {V V' : X.Opens} (hle : V' ≤ V)

theorem GroundTheory.Arith.SchemeCoh.resFA_apply (m : Γ(F, V)) : resFA (A := A) F hle m = resF F hle m := by sorry
