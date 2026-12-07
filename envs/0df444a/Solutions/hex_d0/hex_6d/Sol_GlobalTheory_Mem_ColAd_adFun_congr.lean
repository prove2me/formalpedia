-- Prove2me | solution 1 for GlobalTheory.Mem.ColAd.adFun_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:59:33.757778+00:00
-- url     : https://prove2.me/submissions/b6ca0db7-00fc-4270-bf67-6a513f2e77ed

import Mathlib
import Definitions.hex_2c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyCongOne
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_0d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormEqOfSplit
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_b3.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryDiagonalBasePointLevelPrime
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_b7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StepZeroTwistReferenceTupleEqId
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_6c.hex_b7.Thm_GlobalTheory_Mass_UnimodLoc_gram
import Theorems.hex_3e.hex_0e.Thm_GlobalTheory_Mem_ColAd_Near_change
import Theorems.hex_64.hex_77.Thm_GlobalTheory_Mem_ColAd_finN_mem
import Theorems.hex_8f.hex_1d.Thm_GlobalTheory_Mem_ColAd_near_ptOf
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.TopStep Matrix
open Formalism.L2.Theta GlobalTheory.Mem.Th Filter Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ColAd
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (θ : InfF D) (V : HSp D) {n : ℕ} [NeZero n] (hn : V.rank = n) {ι : Type} [Fintype ι] (t : ι ≃ D.what₂.Tau)
  {K : Type} [Field K] [NumberField K] [StarRing K] (emb : ι → D.host.E →+* K) (σ : K →+* ℂ)
  {ST SG Q : Finset (HeightOneSpectrum (𝓞 D.host.E))} (S : GStep D.host.E K n) (b : S.β)
  (pt : DecoF D.host.E n ST SG Q → S.D b) (c : ℕ) (x₀ : GL (Fin n) (AfE D.host.F D.host.E)) (l : (Fr emb σ n → ℂ) →ₗ[ℂ] ℂ)
variable {S b pt c emb σ} {lam : ι → DomWeight n} {φ : S.Cl → Fr emb σ n → ℂ}
variable {V x₀}
namespace GlobalTheory.Mem.ColAd
theorem _root_.solution (hG : V.gram = 1) (hx : x₀ ∈ UAd D.sp.cm n) {x₁ : GL (Fin n) (AfE D.host.F D.host.E)} (hx' : x₁ ∈ UAd D.sp.cm n)
    {p₀ : DecoF D.host.E n ST SG Q} (h₀ : Near c x₀ p₀) (h₁ : Near c x₁ p₀) (hp : PtLaw S b pt c) (hφ : φ ∈ S.Fi emb σ lam) :
    adFun θ V hn t emb σ S b pt c x₀ l φ = adFun θ V hn t emb σ S b pt c x₁ l φ := funext fun g => by
  have h := near_ptOf (ST := ST) (SG := SG) (Q := Q) D.sp.cm c (mul_mem (finN_mem hn hG g) hx)
  rw [adFun_eq θ hn t l hG hx hp hφ h, adFun_eq θ hn t l hG hx' hp hφ (Near.change D.sp.cm hx hx' h₀ h₁ h)]
end GlobalTheory.Mem.ColAd
