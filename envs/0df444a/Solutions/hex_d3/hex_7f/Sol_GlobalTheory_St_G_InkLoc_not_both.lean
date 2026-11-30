-- Prove2me | solution 1 for GlobalTheory.St.G.InkLoc.not_both
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:29:47.913291+00:00
-- url     : https://prove2.me/submissions/107b0c10-f31d-4060-8117-32a8d0630ce7

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicProperties
import Definitions.hex_9a.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemAdelicSpanOfLatticeIffForallPlace
import Definitions.hex_d1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeCarryIffForallPlace
import Definitions.hex_8f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeFrameConditionCharacterLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open Formalism.UG.P
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.InkLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable {σ : E →ₐ[F] E} {J : Matrix (Fin n) (Fin n) E} {k : ℕ} {gp : Fin 2 → ℕ}
  {L : Submodule (𝓞 E) (Fin n → E)}
namespace GlobalTheory.St.G.InkLoc
theorem _root_.solution (hp : ∀ i, (gp i).Prime) (hne : gp 0 ≠ gp 1) (v : HeightOneSpectrum (𝓞 F))
    (h0 : (gp 0 : 𝓞 F) ∈ v.asIdeal) (h1 : (gp 1 : 𝓞 F) ∈ v.asIdeal) : False := by
  have hc : Nat.Coprime (gp 0) (gp 1) := (Nat.coprime_primes (hp 0) (hp 1)).mpr hne
  have h := Nat.gcd_eq_gcd_ab (gp 0) (gp 1)
  rw [hc.gcd_eq_one] at h
  have h' := congrArg (Int.cast : ℤ → 𝓞 F) h
  push_cast at h'
  have hone : (1 : 𝓞 F) ∈ v.asIdeal := by
    rw [h']
    exact v.asIdeal.add_mem (v.asIdeal.mul_mem_right _ h0) (v.asIdeal.mul_mem_right _ h1)
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hone)
end GlobalTheory.St.G.InkLoc
