-- Prove2me | solution 1 for GlobalTheory.LieRead.CovolBasis.norm_natCast_of_not_dvd
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T21:12:34.636239+00:00
-- url     : https://prove2.me/submissions/549e3738-2107-4292-8079-299c2e2f28b2

import Mathlib
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPart
import Definitions.hex_df.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SuccessiveMinimaPositiveNorms
import Definitions.hex_5b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePadicGradingDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt GlobalTheory.LieRead Matrix
open GlobalTheory GlobalTheory.LieRead GlobalTheory.LieRead.CovolBasis
theorem _root_.solution (p : ℕ) [Fact p.Prime] {s : ℕ} (h : ¬ p ∣ s) : ‖(s : ℂ_[p])‖ = 1 := by
  have hc : p.Coprime s := (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).2 h
  have e : ((s : ℕ) : ℂ_[p]) = (((s : ℕ) : ℚ_[p]) : ℂ_[p]) := by simp
  rw [e, PadicComplex.norm_extends']
  simpa using hc
