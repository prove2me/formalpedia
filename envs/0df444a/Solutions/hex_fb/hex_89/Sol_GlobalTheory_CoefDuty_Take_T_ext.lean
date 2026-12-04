-- Prove2me | solution 1 for GlobalTheory.CoefDuty.Take.T_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:16:09.72549+00:00
-- url     : https://prove2.me/submissions/3bb82ff7-5424-473e-8cbc-d2d2e22dd42c

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_d2.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LocalisationCoefficientExtensionIsWildInertiaCyc
import Definitions.hex_ca.hex_eb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SSAscent
import Definitions.hex_33.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoefRingTakenOfLocalisationCoefficientExte
import Theorems.hex_49.hex_11.Thm_GlobalTheory_CoefDuty_Take_adjoin_eq_span
import Theorems.hex_bc.hex_c0.Thm_GlobalTheory_BlockComplement_HasTrace_congr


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
theorem _root_.solution : Subalgebra.toSubmodule (N₁.T i₁) = Submodule.span (N₁.O i₁)
    ((fun f : N₁.X i₁ → N₀.O i₀ => fun x => a.φ (f x)) '' (pullT a.e (N₀.T i₀) : Set _)) := by
  rw [← N₁.T_gen i₁, ← N₀.T_gen i₀, pullT, AlgHom.map_adjoin, ← adjoin_eq_span]
  congr 2
  ext f
  constructor
  · rintro ⟨v, k, h1, h2, h3, h4, h5, h6, rfl⟩
    obtain ⟨k1, k2, k3, k4⟩ := (a.out v).1 ⟨h1, h2, h3, h4⟩
    exact ⟨_, ⟨_, ⟨v, k, k1, k2, k3, k4, h5, h6, rfl⟩, rfl⟩, funext fun x => (a.hT v k x ⟨h1, h2, h3, h4⟩ h5 h6).symm⟩
  · rintro ⟨_, ⟨_, ⟨v, k, h1, h2, h3, h4, h5, h6, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨k1, k2, k3, k4⟩ := (a.out v).2 ⟨h1, h2, h3, h4⟩
    exact ⟨v, k, k1, k2, k3, k4, h5, h6, funext fun x => (a.hT v k x ⟨k1, k2, k3, k4⟩ h5 h6).symm⟩
end GlobalTheory.CoefDuty.Take
