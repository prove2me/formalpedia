-- Prove2me | solution 2 for GlobalTheory.TiedUnif.phiC_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:20:26.522917+00:00
-- url     : https://prove2.me/submissions/02c512db-05b6-40f0-bf07-7ce9eb086c25

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_be.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LUnifOfRhoGeoEquivAll
import Theorems.hex_a3.hex_94.Thm_GlobalTheory_TiedUnif_phiC_eq_phiAt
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
open NumberField Module MeasureTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
  Formalism.IndefR.FWT
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.TiedUnif
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)}
  {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
variable {O : ∀ i, OMDat T.toCore R i Unit (fun _ => A.μ0)}
namespace GlobalTheory.TiedUnif
theorem _root_.solution (hc : R.grp_chiW) {i : Fin D.R.m} {σ' : T.Q.c.F →+* ℂ} {hV : T.V ((i : ℕ) + 1) σ' = Wc D i}
    (hq : EqAt T R κ (O i) σ' hV (T.cE ((i : ℕ) + 1) σ')) (g : G) (k : GA D (Wc D i))
    (hk : IsLevelLift (Wc D i) (R.βW i) (R.datWp i R.triv) (R.eG g) k) (f : T.R ((i : ℕ) + 1))
    (hf : f ∈ T.cuspA ((i : ℕ) + 1) (wtA (κ i)) (κ i).n) :
    actLev T.Q.c (O i).lev2 g f ∈ T.cuspA ((i : ℕ) + 1) (wtA (κ i)) (κ i).n ∧
      ∃ y : T.Q.c.F, (((R.FW i).chi g : D.what₂.LLˣ) : D.what₂.LL) = algebraMap T.Q.c.F D.what₂.LL y ∧
        ∀ h, phiC T hV (wtA (κ i)) (actLev T.Q.c (O i).lev2 g f) h = σ' y * phiC T hV (wtA (κ i)) f (h * k) := by
  obtain ⟨h1, y, hy, h2⟩ := hq g k hk f hf
  refine ⟨h1, y, D.what₂.embLL.injective ((hc i g).trans hy.symm), fun h => ?_⟩
  rw [phiC_eq_phiAt, phiC_eq_phiAt, h2, mul_left_comm]
end GlobalTheory.TiedUnif
