-- Prove2me | solution 1 for P2M_GlobalTheory_ThK_RealK_cPair_eq_c__8e26caf49522
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:20:57.277562+00:00
-- url     : https://prove2.me/submissions/79740c6b-86ee-4095-be61-61dd66a5de1b

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieElementsGenerateOneParamLines
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedAdjoint
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenSubHwOfSurjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.RealK
open scoped TensorProduct Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory.RealLift.OneParam GlobalTheory.ThK.DescB
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n R S : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
variable (τ : ∀ w : InfinitePlace F, EmbOver E w) (w : InfinitePlace F)
variable {τ w} {C : Matrix (Fin n) (Ix R S) ℂ} {T : Submodule ℂ (UA σ J → ℂ)}
variable {a a' p q i j : ℕ} (κ : ℤ)
namespace GlobalTheory.ThK.RealK
theorem _root_.solution (hi : i ≤ p) (ha : p + i ≤ a) : cPair (a - p - i) (p - i) = c₂ a p := by
  rw [cPair, c₂, Nat.sub_sub, Nat.cast_sub ha, Nat.cast_sub hi]; push_cast; ring
end GlobalTheory.ThK.RealK
