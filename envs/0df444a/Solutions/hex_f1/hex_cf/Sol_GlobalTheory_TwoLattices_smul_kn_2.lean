-- Prove2me | solution 2 for GlobalTheory.TwoLattices.smul_kn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:30:56.432884+00:00
-- url     : https://prove2.me/submissions/c0d92b58-0022-4af4-a291-66bb4489712e

import Mathlib
import Definitions.hex_b0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexCj
import Definitions.hex_9f.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteStabMono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ClassRefine GlobalTheory.ClassPet
noncomputable section
open GlobalTheory GlobalTheory.TwoLattices
open scoped Classical
variable {G : Type} [Group G]
variable {W X : Type} [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.TwoLattices
theorem _root_.solution (δ : G) (k : Kn G X) (p : G × G) : (δ • k) p = k (δ⁻¹ * p.1, δ⁻¹ * p.2) := rfl
end GlobalTheory.TwoLattices
