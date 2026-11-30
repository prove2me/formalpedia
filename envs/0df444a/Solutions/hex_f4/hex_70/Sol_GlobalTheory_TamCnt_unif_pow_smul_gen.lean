-- Prove2me | solution 1 for GlobalTheory.TamCnt.unif_pow_smul_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:23:05.2008+00:00
-- url     : https://prove2.me/submissions/c1d79900-a2a2-437c-a667-fddaeef5e1e6

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_5a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionUniformizerPower
import Theorems.hex_df.hex_c1.Thm_GlobalTheory_TamCnt_unif_tmul_pow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.SUCong
noncomputable section
open GlobalTheory GlobalTheory.TamCnt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.TamCnt
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (π : 𝓞 F) (k : ℕ) (b : Fv F v) (x : Fin n → E) :
    ((1 : Fv F v) ⊗ₜ[F] algebraMap F E (π : F)) ^ k • (fun j => b ⊗ₜ[F] x j) =
      fun j => (b * algebraMap F (Fv F v) (π : F) ^ k) ⊗ₜ[F] x j := by
  rw [unif_tmul_pow, ← map_pow (algebraMap F E), ← map_pow (algebraMap F (Fv F v))]
  funext j
  rw [Pi.smul_apply, smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← Algebra.smul_def,
    mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul]
end GlobalTheory.TamCnt
