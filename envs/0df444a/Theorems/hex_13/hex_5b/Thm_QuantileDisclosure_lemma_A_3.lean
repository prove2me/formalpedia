-- Prove2me | Theorems.hex_13.hex_5b.Thm_QuantileDisclosure_lemma_A_3
-- name    : QuantileDisclosure.lemma_A_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:57:49.938866+00:00
-- url     : https://prove2.me/theorems/135ba359-8ed1-5678-ad67-45825e2ad2c0
-- title:
--   Lemma A.3 — separable CMRS representation
-- statement:
--   Every CMRS valuation has a representation $v(\theta,\omega)=a(\omega)+b(\omega)u(\theta)$ with $a,b,u\ge0$, $u$ nondecreasing, and $u(0)=0$.
--
--   Differences from the source:
--   - reading: Assumption 2 (CMRS): v increasing in quality with the printed ratio of type-derivatives equal to tau(omega1)/tau(omega2) → v non-decreasing in quality, differentiable in type on [0,1], and dv/dtheta(theta,omega1)*tau(omega2) = dv/dtheta(theta,omega2)*tau(omega1) for some tau not identically zero (IsCMRS); reason: the paper calls theta*omega and theta(1-omega)+omega CMRS (pp. 32, 36), which are constant in quality at a boundary type and have zero type-derivatives where the printed ratio is undefined; the cross-multiplied form is the separability the proof of Lemma A.3 uses
-- source:
--   arXiv:2602.01066v1, Lemma A.3, p. 33 (PDF 33)

import Definitions.hex_24.hex_7e.Def_QuantileDisclosure_Cmrs

namespace QuantileDisclosure

/-- arXiv:2602.01066v1, Lemma A.3 (p. 33), under the declared cross-multiplied CMRS reading. -/
theorem lemma_A_3 (v : Valuation) (hv : IsCMRS v) :
    ∃ (a b u : Quality → ℝ), IsSeparableRepresentation v a b u := by sorry

end QuantileDisclosure
