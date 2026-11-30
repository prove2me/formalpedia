-- Prove2me | solution 1 for GlobalTheory.OverCompare.map_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:21:59.83616+00:00
-- url     : https://prove2.me/submissions/4c79513a-009d-435b-9f7d-ef7eadb8babc

import Mathlib
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SplittingProjection
import Definitions.hex_04.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_OverPlaceIntegralForm
import Definitions.hex_d2.hex_86.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGlobalUniformizerResidueRepresentatives
import Definitions.hex_39.hex_3d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SplitUnitaryGroupIso
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_93.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuedAlgebraMapLtOneIff
import Theorems.hex_bc.hex_87.Thm_GlobalTheory_OverCompare_absNorm_le_of_map_le
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OverCompare
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)}
namespace GlobalTheory.OverCompare
theorem _root_.solution (hdeg : Module.finrank F E = 2) (P Q : HeightOneSpectrum (𝓞 E)) (hne : P ≠ Q)
    (hP : v.asIdeal.map (algebraMap (𝓞 F) (𝓞 E)) ≤ P.asIdeal)
    (hQ : v.asIdeal.map (algebraMap (𝓞 F) (𝓞 E)) ≤ Q.asIdeal) :
    v.asIdeal.map (algebraMap (𝓞 F) (𝓞 E)) = P.asIdeal * Q.asIdeal := by
  have hco : P.asIdeal ⊔ Q.asIdeal = ⊤ :=
    P.isMaximal.coprime_of_ne Q.isMaximal (fun h => hne (HeightOneSpectrum.ext h))
  have hle : v.asIdeal.map (algebraMap (𝓞 F) (𝓞 E)) ≤ P.asIdeal * Q.asIdeal := by
    rw [Ideal.mul_eq_inf_of_coprime hco]; exact le_inf hP hQ
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.2 hle
  have hn := congrArg Ideal.absNorm hJ
  have hr : Module.finrank (𝓞 F) (𝓞 E) = 2 := by
    rw [← hdeg, IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E]
  rw [Ideal.absNorm_algebraMap, hr, map_mul, map_mul] at hn
  have h1 := absNorm_le_of_map_le P hP
  have h2 := absNorm_le_of_map_le Q hQ
  have h0 : 0 < Ideal.absNorm v.asIdeal :=
    Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)
  have hJ1 : Ideal.absNorm J = 1 := by
    have h3 : Ideal.absNorm v.asIdeal ^ 2 ≤ Ideal.absNorm P.asIdeal * Ideal.absNorm Q.asIdeal := by
      rw [sq]; exact Nat.mul_le_mul h1 h2
    have h4 : 0 < Ideal.absNorm v.asIdeal ^ 2 := by positivity
    generalize Ideal.absNorm P.asIdeal * Ideal.absNorm Q.asIdeal = m at *
    generalize Ideal.absNorm v.asIdeal ^ 2 = a at *
    generalize Ideal.absNorm J = j at *
    rcases j with _ | _ | j
    · omega
    · rfl
    · nlinarith
  rw [hJ, Ideal.absNorm_eq_one_iff.1 hJ1, Ideal.mul_top]
end GlobalTheory.OverCompare
