-- Prove2me | solution 1 for GlobalTheory.HeckeParts.inner_hecke
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:39:04.538949+00:00
-- url     : https://prove2.me/submissions/0956c36a-320e-461d-9dbb-ff698f4a8fd7

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_03.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DcOpCommOfCommute
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_91.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleCosetSumFundamentalDomain
import Definitions.hex_78.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicativeInnerProductModel
import Definitions.hex_7b.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeElementComponentMemStandardDoubleCoset
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_0e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAntiStatement
import Definitions.hex_ce.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlacesStatement
import Definitions.hex_ae.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermitiStatement
import Definitions.hex_4f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffHeckePolyOfComplex
import Theorems.hex_f6.hex_4c.Thm_GlobalTheory_HeckeParts_rInv_of_mem
import Theorems.hex_59.hex_75.Thm_GlobalTheory_HeckeParts_exists_isMultIP
import Theorems.hex_49.hex_8a.Thm_GlobalTheory_HeckeParts_ipM_congr
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_1c.hex_fe.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_countableGamma
import Theorems.hex_3b.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_topGroupHA
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d0.hex_b9.Thm_GlobalTheory_MultMem_mem_mult_iff
import Theorems.hex_b8.hex_34.Thm_GlobalTheory_T_isMulRightInvariant_haar_adelicUnitaryGroup_hermitianSpace
import Theorems.hex_14.hex_3d.Thm_GlobalTheory_doubleCosetSum_adjoint
import Theorems.hex_05.hex_d6.Thm_UpperTheory_MU_aut


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.NTheta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Bridge Polynomial
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeckeParts
variable {D : D7} {V : HSp D}
variable {β : GL (Fin V.rank) (Lev.EAf D)} {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} {N : ℕ}
  {L : LevDat D.host.E ℂ V.rank} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)}
  {S : D.what₂.Tau → SPar} {M : DSModel V S}
variable {μ : Measure (GA D V)} {𝓕 : Set (GA D V)} {HM : HMod (MMap M)} {U : Submodule ℂ (MMap M)} {c : ℂ}
namespace GlobalTheory.HeckeParts
theorem _root_.solution (hχ : ∀ k ∈ levG V β L, levChi V β L k = 1) (hμ : μ.IsHaarMeasure)
    (h𝓕 : IsFundamentalDomain (GQ V) 𝓕 μ) (h : HM.Is U fun T T' => c * ipM M μ 𝓕 T T')
    (hU : U ≤ Mult θ M (levS V β L) (levChi V β L)) {x : GA D V} {A A' : Finset (GA D V)} (hA : IsDC (levG V β L) x A)
    (hA' : IsDC (levG V β L) x⁻¹ A') (hc : A.card = A'.card) {t t' : Module.End ℂ HM.H}
    (ht : ∀ y, HM.e (t y) = heckeOn M A (HM.e y)) (ht' : ∀ y, HM.e (t' y) = heckeOn M A' (HM.e y)) (y y' : HM.H) :
    ⟪t y, y'⟫_ℂ = ⟪y, t' y'⟫_ℂ := by
  haveI : IsTopologicalGroup (GA D V) := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.topGroupHA _ _
  haveI : BorelSpace (GA D V) := ⟨rfl⟩
  haveI : Countable (GQ V) := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.countableGamma _ _
  haveI := GlobalTheory.T.isMulRightInvariant_haar_adelicUnitaryGroup_hermitianSpace D V μ hμ
  have hm : ∀ z, HM.e z ∈ Mult θ M (levS V β L) (levChi V β L) := fun z => hU (h.2.1 ▸ LinearMap.mem_range_self _ z)
  have ha : ∀ z v, IsAutFun V (HM.e z v) := fun z v =>
    (((GlobalTheory.MultMem.mem_mult_iff _ _ _ _ _ _ _ _).1 (hm z)).aut v).toIsAutFun
  have hi : ∀ z v, IntegrableOn (fun g => star (HM.e z v g) * HM.e z v g) 𝓕 μ := fun z v =>
    ((exists_isMultIP h z z).choose_spec v v).1
  have hd : ∀ {x : GA D V} {A : Finset (GA D V)}, IsDC (levG V β L) x A →
      ∀ a ∈ A, ∃ k₁ ∈ levG V β L, ∃ k₂ ∈ levG V β L, a = k₁ * x * k₂ := fun hA a ha => by
    obtain ⟨k₁, k₂, e⟩ := hA.1 a ha
    exact ⟨k₁, k₁.2, k₂, k₂.2, e⟩
  have key : ∀ v v', ∫ g in 𝓕, star (HM.e (t y) v g) * HM.e y' v' g ∂μ =
      ∫ g in 𝓕, star (HM.e y v g) * HM.e (t' y') v' g ∂μ := by
    intro v v'
    rw [ht, ht']
    exact GlobalTheory.doubleCosetSum_adjoint μ (GQ V) (levG V β L) 𝓕 x A A' (HM.e y v) (HM.e y' v') h𝓕 (hd hA) (hd hA') hc
      (ha y v).cont (ha y' v').cont (ha y v).left (ha y' v').left (rInv_of_mem hχ (hm y) v) (rInv_of_mem hχ (hm y') v')
      (hi y v) (hi y' v')
  rw [h.2.2, h.2.2]
  refine congrArg _ (ipM_congr (funext fun a => propext ⟨fun H v v' => ⟨?_, ?_⟩, fun H v v' => ⟨?_, ?_⟩⟩))
  · exact ((exists_isMultIP h y (t' y')).choose_spec v v').1
  · rw [← key, (H v v').2]
  · exact ((exists_isMultIP h (t y) y').choose_spec v v').1
  · rw [key, (H v v').2]
end GlobalTheory.HeckeParts
