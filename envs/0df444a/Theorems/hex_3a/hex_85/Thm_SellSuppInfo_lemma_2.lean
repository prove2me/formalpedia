-- Prove2me | Theorems.hex_3a.hex_85.Thm_SellSuppInfo_lemma_2
-- name    : SellSuppInfo.lemma_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:30:06.093023+00:00
-- url     : https://prove2.me/theorems/3a853514-88b3-5c78-8949-622c68103e70
-- title:
--   Lemma 2 — full surplus extraction iff V̲(π) = Ū − U(π) for every type
-- statement:
--   Let $\mathcal T$ be a finite set of types. The data broker extracts the full surplus on $\mathcal T$ (Definition 1) if and only if $\underline V(\pi)=\bar U-U(\pi)$ for all $\pi\in\mathcal T$.
--
--   Differences from the source:
--   - encoding: signals as finite partitions of Ω × [0,1] into (Lebesgue) measurable messages; U(π) = Σ µ(s) u(s) with posteriors µ(ω|s) → Signal: Finset of nonempty sets with Borel-measurable sections partitioning Ω × unitInterval; U(π) = Σ_s max_a Σ_ω µ0(ω) µ(s|ω) u(a,ω), the join value (7) summed over all pairs; reason: Lean convention; µ(s)·u(s) equals the unnormalized max for µ(s) > 0, null messages and null intersections contribute 0 as in (4) and (7); a Lebesgue-measurable message agrees with a Borel one up to a null set and every value depends on messages only through the measures of their sections, so restricting to Borel messages changes no value; same instances
--   - reading: T a finite set of types and F a distribution over T → T finite; no F; reason: F enters neither Definition 1 nor (10) (p. 11: the results hold for any distribution over types)
-- source:
--   Skënderaj, Selling Supplemental Information, arXiv:2511.14103v3, Lemma 2, p. 16

import Mathlib
import Definitions.hex_58.hex_83.Def_SellSuppInfo_Model
import Definitions.hex_b7.hex_40.Def_SellSuppInfo_Screening

namespace SellSuppInfo

/-- **Lemma 2** (Skënderaj, Selling Supplemental Information, arXiv:2511.14103v3, Lemma 2,
p. 16). Let `T` be a finite set of types. The data broker extracts the full surplus
(Definition 1) if and only if `V̲(π) = Ū − U(π)` for all `π ∈ T`.

**Formalization Note.** The distribution `F` over `T` in the source statement enters neither
Definition 1 nor `V̲(π)`, so it is not a parameter. -/
theorem lemma_2 {Ω A : Type*} [Fintype Ω] [Fintype A] (D : DecisionProblem Ω A)
    (T : Set (Signal Ω)) (hT : T.Finite) :
    FullSurplusExtraction D T ↔ ∀ π ∈ T, Vlow D T π = Ubar D - U D π := by sorry

end SellSuppInfo
