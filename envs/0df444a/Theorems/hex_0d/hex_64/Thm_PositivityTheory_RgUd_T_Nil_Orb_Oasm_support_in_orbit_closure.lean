-- Prove2me | Theorems.hex_0d.hex_64.Thm_PositivityTheory_RgUd_T_Nil_Orb_Oasm_support_in_orbit_closure
-- name    : PositivityTheory.RgUd.T.Nil.Orb.Oasm.support_in_orbit_closure
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:02:11.267655+00:00
-- url     : https://prove2.me/theorems/0d64c694-27a0-5ef3-86f3-cf87320a4700
-- title:
--   Oasm: support in orbit closure
-- statement:
--   The Oasm construction uses the support in orbit closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/OrbitIntegrals/SupportedComposition/ProjectionOfOrbitClosure.lean#L326-L361
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/OrbitIntegrals/SupportedComposition/ProjectionOfOrbitClosure.lean#L326-L361

import Definitions.hex_4b.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ZNClosed
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_05.hex_8a.Def_GroundTheory_AutomorphicForms_ContragredientTranspose_GelfandKazhdan
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
import Definitions.hex_5f.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_SupportedComposition_ProjectionOfOrbitClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil Set Polynomial
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb PositivityTheory.RgUd.T.Nil.Orb.Oasm
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
attribute [local instance] PositivityTheory.RgUd.T.Nil.Orb.Oasm.instT2k''
attribute [local instance] PositivityTheory.RgUd.T.Nil.Orb.Oasm.instTDk
attribute [local instance] PositivityTheory.RgUd.T.Nil.Orb.Oasm.instSCk
attribute [local instance] PositivityTheory.RgUd.T.Nil.Orb.Oasm.instTDM
attribute [local instance] PositivityTheory.RgUd.T.Nil.Orb.Oasm.instSCM
variable {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)}

theorem PositivityTheory.RgUd.T.Nil.Orb.Oasm.support_in_orbit_closure (h1 : ZNClosed (k := k)) (h2 : FibZN (k := k)) (hZ : CR Z) {c : Matrix (Fin n) (Fin n) k}
    (hc : c ∈ Z) {ξ : (Sp k n → ℂ) →ₗ[ℂ] ℂ} (hs : Supp ξ (Fib Z (qZ Z c))) (hk : Kills ξ (UU ∩ {p | p.1 ∉ ZN Z})) :
    SuppU ξ (C0 Z c) := by sorry
