-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitInf.splitE_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:04:17.102054+00:00
-- url     : https://prove2.me/submissions/aeaaff79-5088-4fd7-8bbb-cf5efa39a829

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_d3.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCornerGL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitInf
variable {G H : Type} [Group G] [Group H]
namespace GlobalTheory.CompanionTheory.SplitInf
theorem _root_.solution (p : G →* H) (s : H →* G) (hps : ∀ y, p (s y) = y) (hc : ∀ y, ∀ k ∈ p.ker, s y * k = k * s y)
    (θ : Monoid.End G) (θ₁ : Monoid.End H) (h : ∀ g, p (θ g) = θ₁ (p g)) (h' : ∀ y, θ (s y) = s (θ₁ y)) (g : G) :
    splitE p s hps hc (θ g) = (θ₁ (splitE p s hps hc g).1, endK p θ θ₁ h (splitE p s hps hc g).2) := by
  refine Prod.ext (h g) (Subtype.ext ?_)
  change θ g * (s (p (θ g)))⁻¹ = θ (g * (s (p g))⁻¹)
  rw [h, map_mul, map_inv, h']
end GlobalTheory.CompanionTheory.SplitInf
