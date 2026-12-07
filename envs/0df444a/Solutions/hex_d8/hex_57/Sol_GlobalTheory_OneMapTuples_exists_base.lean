-- Prove2me | solution 1 for GlobalTheory.OneMapTuples.exists_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:52:41.094387+00:00
-- url     : https://prove2.me/submissions/07092075-5906-4266-b413-9383e72d67e0

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId
import Definitions.hex_1d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CXiValIff
import Definitions.hex_bd.hex_53.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SecBCAndCuspBC
import Definitions.hex_37.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ActLevAndActBC
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_49.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlaceExtensionValues
import Definitions.hex_d2.hex_73.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicCuspFormAutomorphicBoundedSquareIntegrable
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicLinearIndependent
import Definitions.hex_2c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsSpanOfOnto
import Definitions.hex_25.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaDataLevelFormsStatement
import Definitions.hex_d8.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelMapExtensionStatement
import Definitions.hex_6d.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneMapOfOfPtIdent
import Theorems.hex_e0.hex_44.Thm_GlobalTheory_OneMapTuples_exists_read
import Theorems.hex_53.hex_d8.Thm_GlobalTheory_OneMapTuples_plc_of_lift
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_e3.hex_5f.Thm_Formalism_L2_PjFree_mem_cusp
import Theorems.hex_aa.hex_20.Thm_Formalism_L2_Pj_mem_cusp
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_9c.hex_38.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_CIndBCNab_hid
import Theorems.hex_a2.hex_66.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqLoc_triv
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_7d.hex_e7.Thm_GlobalTheory_IsGradedMap_liftQ
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_1e.hex_df.Thm_GlobalTheory_TrivSubscheme_TrivOver_triv
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.OneMapTuples
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
  Formalism.IndefR.Mult Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {i : Fin D.R.m}
  {κ : WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ : (R.MW i (sg0 D A)).Vec}
  {ι : (T.Q.Dw ((i : ℕ) + 1)).La →ₗ[𝓞 D.host.E] (Fin (Wc D i).rank → D.host.E)}
  {x₀ : (D.host.E →+* ℂ) → Matrix (Fin D.R.r) (Fin D.R.r) ℂ}
set_option maxHeartbeats 1000000
namespace GlobalTheory.OneMapTuples
theorem _root_.solution (hV : T.V ((i : ℕ) + 1) T.σ₀ = Wc D i) (hn : κ.n = (Vc D i).rank)
    {O : OMDat T.toCore R i Unit fun _ => A.μ0} (hP : O.Pins κ v₀ ι x₀) {ph : ℂ}
    (hrow : O.OneMapOf κ v₀ (T.cE ((i : ℕ) + 1) O.s0) ph)
    (k : G → GA D (Wc D i)) (hk : ∀ g, Lev.IsLevelLift (Wc D i) (R.βW i) (R.datWp i R.triv) (R.eG g) (k g))
    {lam : AutQ (Wc D i) → ℂ} {z₀ : G} {c0 : ℂ} (hid : PtIdent O κ lam z₀ c0) :
    ∃ z₁ ∈ Subgroup.center G, ∃ s₁ s₀ : ℂ, s₁ ∈ D.what₂.embLL.toRatAlgHom.fieldRange ∧ (∃ m : ℕ, 0 < m ∧ s₁ ^ m = 1) ∧
      s₀ ∈ D.what₂.embLL.toRatAlgHom.fieldRange ∧ (∃ m : ℕ, 0 < m ∧ s₀ ^ m = 1) ∧
      ∀ y, ∃ Φ, InForms T ((i : ℕ) + 1) hV (wtA κ) κ.n O.c'.F Φ ∧
        (∀ q, ph * liftQ R i v₀ A.μ0 y q =
          s₁ * (lieFac (T.Q.Dw ((i : ℕ) + 1)) (xiR D) (wtA κ) : ℂ) * (chiG R i z₁ * Φ (q.out * k z₁))) ∧
        ∀ q, c0 * (cQ T i hV q * liftQ R i v₀ A.μ0 y q) = s₀ * lam q * (chiG R i z₀ * Φ (q.out * k z₀)) := by
  obtain ⟨hE, ⟨-, -, -, -, -, z₁, hz₁, h1⟩, -⟩ := hrow
  obtain ⟨s₁, a1, a2, h1⟩ := h1 ()
  obtain ⟨s₀, b1, b2, h0⟩ := hid ()
  refine ⟨z₁, hz₁, s₁, s₀, a1, a2, b1, b2, fun y => ?_⟩
  obtain ⟨x, hx, e⟩ := plc_of_lift hP () y
  obtain ⟨⟨f, hf, hf'⟩, h2⟩ := h1 x hx
  have hs := ((mem_cusp _ _ _ _ _ _).1 hf).1
  obtain ⟨Φ, hΦ, h3⟩ := exists_read O κ hV hn hE hP.act.1 k hk hf
  refine ⟨Φ, hΦ, fun q => ?_, fun q => ?_⟩
  · have h4 : ph * O.thAd () x q = s₁ * T.cE ((i : ℕ) + 1) O.s0 (O.dict q.out).1 *
      (lieFac (T.Q.Dw ((i : ℕ) + 1)) (xiR D) (wtA κ) : ℂ) * rdQ O z₁ f q := h2 f hs hf' q
    rw [← h3 z₁ q, ← e, h4]
    ring
  · have h4 := h0 x hx f hs hf' q
    have h5 : cQ T i hV q = T.cE ((i : ℕ) + 1) O.s0 (O.dict q.out).1 := rfl
    rw [← h3 z₀ q, ← e, h5, mul_left_comm, h4]
    ring
end GlobalTheory.OneMapTuples
