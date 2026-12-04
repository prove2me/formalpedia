-- Prove2me | solution 1 for P2M_GlobalTheory_CoefDuty_Take_continuous___262dc961a163
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:59:43.072268+00:00
-- url     : https://prove2.me/submissions/2c44e494-8eb4-4c61-ba1a-5edd7cfd4222

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_d2.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LocalisationCoefficientExtensionIsWildInertiaCyc
import Definitions.hex_ca.hex_eb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SSAscent
import Definitions.hex_33.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoefRingTakenOfLocalisationCoefficientExte
import Theorems.hex_f2.hex_f8.Thm_GlobalTheory_CoefDuty_Take_exists_algebra
import Theorems.hex_1d.hex_e4.Thm_GlobalTheory_CoefDuty_Take_continuous_of_isLocalHom
import Theorems.hex_fc.hex_e9.Thm_P2M_GlobalTheory_CoefDuty_Model___injective_ad1880e34431


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
open GlobalTheory GlobalTheory.CoefDuty GlobalTheory.CoefDuty.Take
open GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N₀ N₁ : NData R H what₂} {A₀ : NAut N₀} {A₁ : NAut N₁}
  {i₀ : N₀.Loc} {i₁ : N₁.Loc} (a : LocExt N₀ N₁ A₀ A₁ i₀ i₁)
namespace GlobalTheory.CoefDuty.Take
theorem _root_.solution : Continuous a.φ := by
  letI := a.φ.toAlgebra
  obtain ⟨_, _, _⟩ := exists_algebra a.l_eq (N₀.O i₀) (N₁.O i₁) a.φ_alg
  haveI : Algebra.IsIntegral (N₀.O i₀) (N₁.O i₁) := Algebra.IsIntegral.tower_top ℤ_[N₁.l i₁]
  haveI : FaithfulSMul (N₀.O i₀) (N₁.O i₁) := (faithfulSMul_iff_algebraMap_injective _ _).2 (Model.φ_injective a)
  haveI : IsLocalHom a.φ := Algebra.IsIntegral.isLocalHom (N₀.O i₀) (N₁.O i₁)
  exact continuous_of_isLocalHom (N₀.O_adic i₀) (N₁.O_adic i₁) a.φ
end GlobalTheory.CoefDuty.Take
