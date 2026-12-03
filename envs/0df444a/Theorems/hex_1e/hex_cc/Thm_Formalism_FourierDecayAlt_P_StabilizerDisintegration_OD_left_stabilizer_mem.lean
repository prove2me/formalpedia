-- Prove2me | Theorems.hex_1e.hex_cc.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OD_left_stabilizer_mem
-- name    : Formalism.FourierDecayAlt.P.StabilizerDisintegration.OD.left_stabilizer_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:37:41.515098+00:00
-- url     : https://prove2.me/theorems/1ecc8dea-97be-5179-8a5e-3324b9793ae7
-- title:
--   OD: left stabilizer mem
-- statement:
--   The OD construction uses the left stabilizer mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightStabilizerMem.lean#L98-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightStabilizerMem.lean#L98-L118

import Definitions.hex_7f.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCharacterOneOfProduct
import Definitions.hex_4c.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightStabilizerMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.OD
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable (S : B.RealPlaceData k r Wp Wq) {γ : B.Mat k r} (hγ : γ ∈ B.GV k r) {w : Equiv.Perm (Fin (r + 1))}
  {d : Fin (r + 1) → ℂ} (hd : ∀ a, d a ≠ 0) (hZw : Zhat k r S.z S.z' γ = C2.monoP w d)
  (hpos : 0 < Gf k r S.z S.z' γ)
  (e : ((C2.Lstidx w → ℂ) × (C2.LPidx w → ℂ)) ≃ᵐ (G.UT (r + 1) → ℂ))
  (he : ∀ p, G.upper (e p) = (lowS w p.1)ᴴ * (lowP w p.2)ᴴ)
include hγ hd hZw hpos he

theorem Formalism.FourierDecayAlt.P.StabilizerDisintegration.OD.left_stabilizer_mem (x : C2.Lstidx w → ℂ) (y : C2.LPidx w → ℂ) : m0L S γ w e x y ∈ C2.N0set k r S.z := by sorry
