-- Prove2me | solution 1 for QSampVerif.HNTest.NativeMeasurement.finalProtocol_of_originalNativeSignedOutput
-- status  : ACCEPTED   (prove)
-- author  : @ethanlee515
-- created : 2026-12-18T20:45:03.3838+00:00
-- url     : https://prove2.me/submissions/b2ff6642-fd7a-4a13-afbd-19d426b31e7a

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_04.hex_26.Def_CVQC_Protocol_61dfe53b40
import Definitions.hex_4c.hex_25.Def_CVQC_Compiler_4613863376

set_option autoImplicit false

open QSampVerif QSampVerif.HNTest QSampVerif.HNTest.NativeMeasurement


open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript

theorem solution
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {Pprep Pstar : ℕ → TargetCircuit → Prover}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hV : V.IsPPT) (hP : IsQPTProver Pstar) (hFit : ProtocolSharedEvalFits V Pprep)
    (hClock : ∀ lam C, V.rounds (commonInput lam C) =
      front.rounds (commonInput lam C)+1+protocolThroughTargetRounds lam C)
    (hHonest : ∃ threshold : ℕ, ∀ lam C, threshold ≤ lam → C.Valid →
      let ε := 4*Real.exp (-(protocolScale lam C.encode.length : ℝ))
      outDist V (Pstar lam C) lam C none ≤ ε ∧
        tvDist (outDist V (Pstar lam C) lam C) (compiledTargetCircuit lam C).pushSome ≤ ε)
    {A : ℝ} (hSigned : ProtocolNativeSignedOutputBound V A) :
    ∃ (V : ClassicalVerifier) (Pstar : ℕ → TargetCircuit → Prover) (c : ℝ),
      V.IsPPT ∧ IsQPTProver Pstar ∧ 0 < c ∧
      (∃ lam₀ : ℕ, ∀ lam : ℕ, lam₀ ≤ lam → ∀ C : TargetCircuit, C.Valid →
        outDist V (Pstar lam C) lam C none ≤ Real.exp (-(c * lam)) ∧
        tvDist (outDist V (Pstar lam C) lam C) C.pushSome ≤ Real.exp (-(c * lam))) ∧
      (∀ q : Polynomial ℕ, ∃ lam₀ : ℕ, ∀ lam : ℕ, lam₀ ≤ lam → ∀ C : TargetCircuit, C.Valid →
        ∀ P : Prover, P.size ≤ q.eval (lam + C.encode.length) →
        ∀ D : QDistinguisher, D.size ≤ q.eval (lam + C.encode.length) →
          advantage D (outDist V P lam C) (idealDist V P lam C) ≤ Real.exp (-(c * lam))) := by
  let K : ℝ := max 4 (2*A+4)
  have hNative := protocolNativeSoundness_of_signedOutput hFront hV hFit hClock A hSigned
  have hComplete (lam : ℕ) (C : TargetCircuit) :
      4*Real.exp (-(protocolScale lam C.encode.length : ℝ)) ≤
        K*Real.exp (-(protocolScale lam C.encode.length : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
  have hSound (lam : ℕ) (C : TargetCircuit) :
      (2*A+4)*Real.exp (-(protocolScale lam C.encode.length : ℝ)) ≤
        K*Real.exp (-(protocolScale lam C.encode.length : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
  have hFinal := finalProtocol_of_nativeOutputBounds V Pstar hV hP K
    (let ⟨threshold,h⟩ := hHonest
     ⟨threshold,fun lam C hLam hC =>
       ⟨(h lam C hLam hC).1.trans (hComplete lam C),(h lam C hLam hC).2.trans (hComplete lam C)⟩⟩)
    (fun q => let ⟨threshold,h⟩ := hNative q
      ⟨threshold,fun lam C hLam hC P hP D hD => (h lam C hLam hC P hP D hD).trans (hSound lam C)⟩)
  obtain ⟨hVPPT,hPQPT,c,hc,hClose,hAdv⟩ := hFinal
  exact ⟨V,Pstar,c,hVPPT,hPQPT,hc,hClose,hAdv⟩
