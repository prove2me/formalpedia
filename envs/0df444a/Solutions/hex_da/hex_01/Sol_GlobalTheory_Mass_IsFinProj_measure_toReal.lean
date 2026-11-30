-- Prove2me | solution 1 for GlobalTheory.Mass.IsFinProj.measure_toReal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:09:05.629234+00:00
-- url     : https://prove2.me/submissions/f6e6d873-f9ec-4c60-b801-4c0110c922d0

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Theorems.hex_fa.hex_64.Thm_GlobalTheory_Mass_finiteClasses_comap
import Theorems.hex_fc.hex_2c.Thm_GlobalTheory_Mass_FiniteClasses_measure_toReal
import Theorems.hex_33.hex_cd.Thm_GlobalTheory_Mass_finiteClasses_unitary
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective
import Theorems.hex_8a.hex_26.Thm_GlobalTheory_Mass_IsFinProj_injOn
import Theorems.hex_85.hex_07.Thm_GlobalTheory_Mass_IsFinProj_map_ratIn
import Theorems.hex_70.hex_62.Thm_GlobalTheory_Mass_IsFinProj_continuous
import Theorems.hex_c2.hex_e2.Thm_GlobalTheory_Mass_IsFinProj_unitaryMass_eq
import Theorems.hex_d2.hex_3c.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_borelHA
import Theorems.hex_1c.hex_fe.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_countableGamma
import Theorems.hex_08.hex_43.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_measurableMulHA
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG
open GlobalTheory GlobalTheory.Mass
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
variable {σ J} {π : HA (AF F) σ J →* HA (Af F) σ J}
namespace GlobalTheory.Mass
namespace IsFinProj
theorem _root_.solution (h : IsFinProj σ J π) (hσ : IsCMExt F E σ) (hJ : IsHermND σ J)
    (hd : IsTotDef σ J) {K : Subgroup (HA (Af F) σ J)} (hc : IsCompact (K : Set (HA (Af F) σ J)))
    (ho : IsOpen (K : Set (HA (Af F) σ J))) (μ : Measure (HA (AF F) σ J)) [μ.IsMulLeftInvariant]
    (hK1 : μ (K.comap π) = 1) {𝓕 : Set (HA (AF F) σ J)} (h𝓕 : IsFundamentalDomain (HFinIn (AF F) σ J) 𝓕 μ) :
    (μ 𝓕).toReal = unitaryMass σ J K := by
  haveI := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.measurableMulHA σ J
  haveI := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.borelHA σ J
  haveI : Countable (ratIn (AF F) σ J) := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.countableGamma σ J
  have hf : FiniteClasses (ratIn (AF F) σ J) (K.comap π) := by
    rw [finiteClasses_comap π _ K h.surjective h.injOn, h.map_ratIn]
    exact finiteClasses_unitary hσ hJ hd hc ho
  rw [h.unitaryMass_eq]
  exact hf.measure_toReal μ (ho.preimage h.continuous).measurableSet hK1 h𝓕
end IsFinProj
end GlobalTheory.Mass
